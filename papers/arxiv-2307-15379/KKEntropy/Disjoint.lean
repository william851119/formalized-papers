import CliquePowers.EntropyMixture
import CliquePowers.EntropyCondition

namespace KKEntropy
open CliquePowers.Entropy Finset Real
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V]

theorem joint_subadditive (P : Law (V×U)) :
    nats P ≤ nats (push P Prod.fst)+nats (push P Prod.snd) := by
  let L := push P Prod.fst
  let R := push P Prod.snd
  let w (z : V×U) := L.mass z.1*R.mass z.2
  have total : ∑ z, w z=1 := by
    simp [w,Fintype.sum_prod_type,←mul_sum,L.total,R.total]
  have cap := log_partition P w (fun z => mul_nonneg (L.nonneg _) (R.nonneg _))
    (fun z hz => mul_pos (push_mass_pos_of P Prod.fst hz) (push_mass_pos_of P Prod.snd hz))
  rw [total,log_one] at cap
  have point (z : V×U) : P.mass z*log (w z)=P.mass z*log (L.mass z.1)+P.mass z*log (R.mass z.2) := by
    rcases (P.nonneg z).eq_or_lt with zero|pos
    · simp [←zero]
    · dsimp only [w]
      rw [log_mul (push_mass_pos_of P Prod.fst pos).ne' (push_mass_pos_of P Prod.snd pos).ne',mul_add]
  change nats P+∑ z, P.mass z*log (w z)≤0 at cap
  simp_rw [point] at cap
  rw [sum_add_distrib] at cap
  have le := nats_push P Prod.fst
  have re := nats_push P Prod.snd
  change nats L = -(∑ z, P.mass z*log (L.mass z.1)) at le
  change nats R = -(∑ z, P.mass z*log (R.mass z.2)) at re
  change nats P ≤ nats L+nats R
  linarith

/-- Lemma 4.5 for the two joint laws of (Y,X₁) and (Y,X₂).  Disjoint
supports make the Bernoulli selector recoverable from its output. -/
theorem disjoint_joint (P Q : Law (V×U))
    (first : push P Prod.fst=push Q Prod.fst) (second : push P Prod.snd=push Q Prod.snd)
    (sep : ∀ z, P.mass z=0 ∨ Q.mass z=0) :
    exp (nats P-nats (push P Prod.fst)) + exp (nats Q-nats (push Q Prod.fst))
      ≤ exp (nats (push P Prod.snd)) := by
  obtain ⟨p,q,hp,hq,one,opt⟩ := optimized_mixture P Q sep
  have cap := joint_subadditive (mix P Q p q hp hq one)
  rw [push_mix,push_mix,←first,←second,mix_self,mix_self,opt] at cap
  have bound := exp_le_exp.mpr cap
  rw [exp_log (add_pos (exp_pos _) (exp_pos _)),exp_add] at bound
  rw [←first,exp_sub,exp_sub,←add_div]
  apply (div_le_iff₀ (exp_pos _)).mpr
  rwa [mul_comm (exp (nats (push P Prod.snd))) _]

/-- The partition formulation in the paper. The outcome space need not give
positive mass to every point. -/
theorem lemma4_5 {Ω : Type*} [Fintype Ω] (P : Law Ω) (X₁ X₂ : Ω→U) (Y : Ω→V)
    (bad : U→V→Prop) (same : push P X₁=push P X₂)
    (one : ∀ a, 0<P.mass a → bad (X₁ a) (Y a)) (two : ∀ a, 0<P.mass a → ¬bad (X₂ a) (Y a)) :
    exp (given P X₁ Y)+exp (given P X₂ Y) ≤ exp (nats (push P X₁)) := by
  let J := push P (fun a => (Y a,X₁ a))
  let K := push P (fun a => (Y a,X₂ a))
  have left : push J Prod.fst=push P Y := push_comp P _ _
  have left' : push K Prod.fst=push P Y := push_comp P _ _
  have right : push J Prod.snd=push P X₁ := push_comp P _ _
  have right' : push K Prod.snd=push P X₂ := push_comp P _ _
  have sep (z : V×U) : J.mass z=0 ∨ K.mass z=0 := by
    by_contra! positive
    obtain ⟨a,ea,pa⟩ := (push_mass_pos_iff P _ z).mp (lt_of_le_of_ne (J.nonneg z) positive.1.symm)
    obtain ⟨b,eb,pb⟩ := (push_mass_pos_iff P _ z).mp (lt_of_le_of_ne (K.nonneg z) positive.2.symm)
    have ex : X₁ a = X₂ b := congrArg Prod.snd (ea.trans eb.symm)
    have ey : Y a = Y b := congrArg Prod.fst (ea.trans eb.symm)
    exact two b pb (by simpa only [←ex,←ey] using one a pa)
  have result := disjoint_joint J K (left.trans left'.symm) (right.trans (same.trans right'.symm)) sep
  rwa [left,left',right] at result

/-- Lemma 4.5 with a common observed prefix. In the symmetric rectangles of
Theorem 4.4 the two one-coordinate marginals agree after retaining the prefix. -/
theorem conditional_disjoint {T : Type*} [Fintype T] (P Q : Law ((T×U)×U))
    (first : push P Prod.fst = push Q Prod.fst)
    (xP : push P (fun z => (z.1.1,z.2)) = push P Prod.fst)
    (xQ : push Q (fun z => (z.1.1,z.2)) = push P Prod.fst)
    (sep : ∀ z, P.mass z=0 ∨ Q.mass z=0) :
    exp (nats P - nats (push P Prod.fst)) + exp (nats Q - nats (push P Prod.fst)) ≤
      exp (nats (push P Prod.fst) - nats (push P (fun z => z.1.1))) := by
  obtain ⟨p,q,hp,hq,one,opt⟩ := optimized_mixture P Q sep
  let N := mix P Q p q hp hq one
  have a : push N Prod.fst = push P Prod.fst := by
    rw [show push N Prod.fst = _ from push_mix ..,←first,mix_self]
  have b : push N (fun z => (z.1.1,z.2)) = push P Prod.fst := by
    rw [show push N (fun z => (z.1.1,z.2)) = _ from push_mix ..,xP,xQ,mix_self]
  have c : push N (fun z => z.1.1) = push P (fun z => z.1.1) := by
    calc _ = push (push N Prod.fst) Prod.fst := (push_comp ..).symm
         _ = _ := by rw [a,push_comp]; rfl
  have cap := conditional_pair N (fun z => z.1.1) (fun z => z.1.2) Prod.snd (a.trans b.symm)
  have id : nats (push N (fun z => ((z.1.1,z.1.2),z.2))) = nats N :=
    nats_push_inj N _ (fun _ _ h => h)
  change nats N = _ at opt
  rw [id,a,c,opt] at cap
  have bound := exp_le_exp.mpr cap
  rw [exp_log (add_pos (exp_pos _) (exp_pos _))] at bound
  rw [exp_sub,exp_sub,←add_div]
  calc
    _ ≤ exp (2*nats (push P Prod.fst)-nats (push P (fun z => z.1.1))) / exp (nats (push P Prod.fst)) :=
      div_le_div_of_nonneg_right bound (exp_pos _).le
    _ = _ := by rw [←exp_sub]; congr 1; ring

end
end KKEntropy
