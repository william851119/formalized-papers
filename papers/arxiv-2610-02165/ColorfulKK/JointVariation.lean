import ColorfulKK.Variation

namespace ColorfulKK
open Finset CliquePowers.Entropy EntropyTuran.Mixture
open scoped Classical
noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem tv_common_kernel (P Q : Law α) (K : α→Law β) : tv (joint P K) (joint Q K)=tv P Q := by
  simp only [tv,Fintype.sum_prod_type,joint,←sub_mul,abs_mul]
  simp [abs_of_nonneg,Law.nonneg,←mul_sum,Law.total]

theorem tv_common_base (P : Law α) (K L : α→Law β) :
    tv (joint P K) (joint P L)=∑a,P.mass a*tv (K a) (L a) := by
  simp only [tv,Fintype.sum_prod_type,joint,←mul_sub,abs_mul,abs_of_nonneg (P.nonneg _),←mul_sum]
  simp only [div_eq_mul_inv,sum_mul,mul_assoc]

theorem tv_mixtures (P Q : Law α) (K L : α→Law β) :
    tv (mixture P K) (mixture Q L)≤(∑a,P.mass a*tv (K a) (L a))+tv P Q := by
  refine (tv_push (joint P K) (joint Q L) Prod.snd).trans ?_
  simpa only [tv_common_kernel,tv_common_base] using tv_triangle (joint P K) (joint P L) (joint Q L)

theorem proposition6_13 (P Q : Law α) (K L : α→Law β) {ε : ℝ}
    (components : ∀a,tv (K a) (L a)≤ε) (selector : tv P Q≤ε) :
    tv (mixture P K) (mixture Q L)≤2*ε := by
  have cap := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (components a) (P.nonneg a))
  rw [←sum_mul,P.total,one_mul] at cap
  linarith [tv_mixtures P Q K L]

/-- The law of (B,A,C) with independent outside coordinates given the center. -/
def fork (P : Law β) (A : β→Law α) (C : β→Law γ) :=
  joint (joint P A) (fun ba=>C ba.1)

theorem tv_conditional_changes (P : Law β) (A : β→Law α) (C C' : β→Law γ) :
    tv (fork P A C) (fork P A C')= tv (joint P C) (joint P C') := by
  rw [fork,fork,tv_common_base,tv_common_base]
  simp [Fintype.sum_prod_type,joint,mul_assoc,←mul_sum,←sum_mul,Law.total]

/-- Proposition 6.16 with the discrepancy of the center marginal restored. -/
theorem proposition6_16 (P Q : Law β) (A A' : β→Law α) (C C' : β→Law γ) :
    tv (fork P A C) (fork Q A' C') ≤ tv (joint P A) (joint Q A') + tv (joint P C) (joint Q C') + tv P Q := by
  have first := tv_triangle (fork P A C) (fork P A C') (fork Q A' C')
  rw [tv_conditional_changes] at first
  have second := tv_triangle (joint P C) (joint Q C') (joint P C')
  rw [tv_common_kernel,tv_symm Q P] at second
  have unchanged : tv (fork P A C') (fork Q A' C')=tv (joint P A) (joint Q A') :=
    tv_common_kernel (joint P A) (joint Q A') (fun ba=>C' ba.1)
  linarith

theorem tv_center (P Q : Law β) (A A' : β→Law α) : tv P Q≤tv (joint P A) (joint Q A') := by
  have fst (R : Law β) (K : β→Law α) : push (joint R K) Prod.fst=R := by
    apply Law.ext_mass
    intro b
    simp [fst_mass,joint,←mul_sum,Law.total]
  simpa only [fst] using tv_push (joint P A) (joint Q A') Prod.fst

theorem proposition6_16_bound (P Q : Law β) (A A' : β→Law α) (C C' : β→Law γ) {x y : ℝ}
    (left : tv (joint P A) (joint Q A')≤x) (right : tv (joint P C) (joint Q C')≤y) :
    tv (fork P A C) (fork Q A' C')≤x+y+min x y := by
  exact (proposition6_16 P Q A A' C C').trans (add_le_add (add_le_add left right)
    (le_min ((tv_center P Q A A').trans left) ((tv_center P Q C C').trans right)))

end
end ColorfulKK
