import ColorfulKK.Pinsker
import ColorfulKK.Resampling

namespace ColorfulKK
open Finset Real CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents
open scoped Classical
noncomputable section
variable {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]

private def cross (P : Law X) (f : X→ℝ) := ∑x,P.mass x*f x

private theorem cross_map (P : Law X) (h : X→Y) (f : Y→ℝ) :
    cross P (f ∘ h)=cross (push P h) f := (push_expect P h f).symm

private theorem cross_transport (A B : Law X) (f : X→Y) (g : Y→ℝ)
    (same : push A f=push B f) : cross A (g ∘ f)=cross B (g ∘ f) := by rw [cross_map,cross_map,same]

private theorem cross_own (P : Law X) : cross P (fun x=>log (P.mass x))= -nats P := by
  simp only [cross,nats,term,sum_neg_distrib,neg_neg]

private theorem cross_joint (R : Law (X×Y)) (P : Law X) (K : X→Law Y) (ac : absContinuous R (joint P K)) :
    klNats R (joint P K)= -nats R - cross R (fun z=>log (P.mass z.1)) - cross R (fun z=>log ((K z.1).mass z.2)) := by
  rw [←cross_own]
  simp only [klNats,cross,←sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rcases (R.nonneg z).eq_or_lt with zero|pos
  · simp [←zero,klTerm]
  have a := pos_of_mul_pos_left (ac z pos) ((K _).nonneg _)
  have b := pos_of_mul_pos_right (ac z pos) (P.nonneg _)
  simp only [klTerm,joint,log_mul a.ne' b.ne']; ring

private theorem gap_sqrt (P Q : Law X) (ac : absContinuous P Q) {ε : ℝ} (gap : klNats P Q≤ε) :
    tv P Q≤sqrt (ε/2) :=
  le_sqrt_of_sq_le (by linarith [pinsker_nats P Q ac])

/-- Conditional resampling preserves two sets of coordinates. The log density
of the resulting Markov law decomposes on exactly these two coordinate sets. -/
theorem resample_gap (R : Law (X×Y)) (P : Law X) (t : X→U) (K : U→Law Y)
    (old : push R Prod.fst=P)
    (match' : push R (fun z=>(t z.1,z.2))=joint (push P t) K) :
    absContinuous R (joint P (K ∘ t)) ∧ klNats R (joint P (K ∘ t))=nats (joint P (K ∘ t))-nats R := by
  let Q := joint P (K ∘ t)
  have abs : absContinuous R Q := by
    intro z pos
    have p := push_mass_pos_of R Prod.fst pos
    rw [old] at p
    have row := push_mass_pos_of R (fun z=>(t z.1,z.2)) pos
    rw [match'] at row
    exact mul_pos p (pos_of_mul_pos_right row (push P t |>.nonneg _))
  refine ⟨abs,?_⟩
  have P1 : push R Prod.fst=push Q Prod.fst := old.trans (joint_fst P (K ∘ t)).symm
  have P2 : push R (fun z=>(t z.1,z.2))=push Q (fun z=>(t z.1,z.2)) := match'.trans (joint_observe P t K).symm
  have a := cross_transport R Q Prod.fst (fun x=>log (P.mass x)) P1
  have b := cross_transport R Q (fun z=>(t z.1,z.2)) (fun z=>log ((K z.1).mass z.2)) P2
  have r := cross_joint R P (K ∘ t) abs
  have s := cross_joint Q P (K ∘ t) (fun _ pos=>pos)
  have self : klNats Q Q=0 := by simp [klNats,klTerm]
  change klNats R Q= -nats R-_ -_ at r
  change klNats Q Q= -nats Q-_ -_ at s
  rw [self] at s
  change cross R (fun z=>log (P.mass z.1))=_ at a
  change cross R (fun z=>log (((K ∘ t) z.1).mass z.2))=_ at b
  rw [a,b] at r
  simp only [Function.comp_apply,Function.comp_def] at r s
  change klNats R Q=nats Q-nats R
  linarith

theorem corollary6_10 (R : Law (X×Y)) (P : Law X) (t : X→U) (K : U→Law Y)
    (old : push R Prod.fst=P) (match' : push R (fun z=>(t z.1,z.2))=joint (push P t) K)
    {ε : ℝ} (gap : nats (joint P (K ∘ t))-nats R≤ε) :
    tv R (joint P (K ∘ t))≤sqrt (ε/2) := by
  obtain ⟨abs,eq⟩ := resample_gap R P t K old match'
  exact gap_sqrt R _ abs (eq.trans_le gap)

theorem corollary6_11 (R : Law (X×Y)) (P : Law X) (S : X→Finset Y) (ne : ∀x,(S x).Nonempty)
    (old : push R Prod.fst=P) (included : ∀ z,0<R.mass z → z.2∈S z.1) {n : ℕ}
    (size : ∀x,0<P.mass x → (S x).card=n) {ε : ℝ} (gap : log n-(nats R-nats P)≤ε) :
    tv R (joint P (fun x=>uniform (S x) (ne x)))≤sqrt (ε/2) := by
  let K (x : X) := uniform (S x) (ne x)
  have hit (z : X×Y) (h : 0<R.mass z) := old ▸ push_mass_pos_of R Prod.fst h
  have val (z : X×Y) (h : 0<R.mass z) : (K z.1).mass z.2=(n:ℝ)⁻¹ := by simp [K,uniform_mass,included z h,size z.1 (hit z h)]
  have np : 0<n := by
    obtain ⟨x,hx⟩ := support_nonempty P
    rw [←size x ((mem_support ..).mp hx)]; exact card_pos.mpr (ne x)
  have abs : absContinuous R (joint P K) := by
    intro z h
    apply mul_pos (hit z h)
    rw [val z h]; positivity
  apply gap_sqrt R _ abs
  rw [cross_joint R P K abs]
  have c1 := cross_map R Prod.fst (fun x=>log (P.mass x))
  rw [old,cross_own] at c1
  have c2 : cross R (fun z=>log ((K z.1).mass z.2))= -log n := by
    have eq (z : X×Y) : R.mass z*log ((K z.1).mass z.2)=R.mass z*(-log n) := by
      rcases (R.nonneg z).eq_or_lt with zero|pos
      · simp [←zero]
      · rw [val z pos,log_inv]
    simp [cross,eq,←sum_mul,R.total]
  change cross R (fun z=>log (P.mass z.1))=_ at c1
  linarith

end
end ColorfulKK
