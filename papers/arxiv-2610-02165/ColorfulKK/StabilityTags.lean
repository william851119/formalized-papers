import ColorfulKK.StabilityMajority

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {I V X T : Type*} [Fintype I] [Nonempty I] [Fintype V] [Fintype X] [Fintype T] {r : ℕ}

theorem mean_sub (P : Law X) (f g : X→ℝ) : mean P (fun x=>f x-g x)=mean P f-mean P g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem tv_maps (P : Law X) (f g : X→T) : tv (push P f) (push P g)≤mean P (indicator (fun x=>f x≠g x)) := by
  obtain ⟨S,hS⟩ := (tv_event_max (push P f) (push P g)).2
  have evt (Q : Law T) : eventMass Q S=mean Q (indicator (fun x=>x∈S)) := by simp [mean_indicator]
  rw [←hS,evt,evt,mean_push,mean_push,←mean_sub]
  apply mean_le; intro x
  by_cases eq : f x=g x
  · by_cases h : g x∈S <;> simp [indicator,eq,h]
  · by_cases a : f x∈S <;> by_cases b : g x∈S <;> simp [indicator,eq,a,b]

def tagPair (G : Graph V r) (z : V×V) := (z,G.color z.1 z.2)

theorem tag_model (G : Graph V r) (H : Graph I r) (A : I→Law V) :
    tv (push (modelPair A) (tagPair G)) (modelColor H A)≤averageWrong G H A := by
  let E := edgeIndices (I:=I)
  let K (ij : I×I) := iid2 (A ij.1) (A ij.2)
  have per (ij : I×I) : tv (push (K ij) (tagPair G)) (push (K ij) (fun z=>(z,H.color ij.1 ij.2)))≤wrongColor G H A ij.1 ij.2 := by
    have b := tv_maps (K ij) (tagPair G) (fun z=>(z,H.color ij.1 ij.2))
    apply b.trans_eq
    simp [mean_indicator,tagPair,wrongColor,K]
    congr 1; ext x; simp
  rw [modelPair,push_mixture]
  have h := tv_mixtures E E (fun ij=>push (K ij) (tagPair G)) (fun ij=>push (K ij) (fun z=>(z,H.color ij.1 ij.2)))
  rw [tv_self,add_zero] at h
  exact h.trans (sum_le_sum fun ij _=>mul_le_mul_of_nonneg_left (per ij) (E.nonneg _))

theorem double_bound (P Q : Law T) (K L : T→Law V) :
    tv (fork P K K) (fork Q L L)≤3*tv (joint P K) (joint Q L) := by
  linarith [proposition6_16 P Q K L K L,tv_center P Q K L]

theorem resample_fork {B : Type*} [Fintype B] (P : Law B) (t : B→T) (y : B→V) :
    push (resample P t y) (fun z=>((t z.1,y z.1),z.2))=fork (push P t) (rowLaw P t y) (rowLaw P t y) := by
  let J := rowLaw P t y
  let obs (a : B) := (t a,y a)
  have seen : push P obs=joint (push P t) J := (resample_pair P t y).symm.trans (joint_observe P t J)
  apply law_ext_mean; intro f
  rw [mean_push,resample,mean_joint,fork,mean_joint,←seen,mean_push]; rfl

end
end ColorfulKK.Stability

namespace ColorfulKK.Triangle
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem lemma6_30 (H : Graph I r) (A : I→Law V) :
    tv (push P (colorView G)) (modelColor H A)≤tv (push P (G.pair 0 1)) (modelPair A)+averageWrong G H A := by
  have l := tv_push (push P (G.pair 0 1)) (modelPair A) (tagPair G)
  rw [push_comp] at l
  have t := tv_triangle (push P (colorView G)) (push (modelPair A) (tagPair G)) (modelColor H A)
  exact t.trans (add_le_add l (tag_model G H A))

end
end ColorfulKK.Triangle
