import Oddtown.FourierBasic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Oddtown
open Finset Matrix AddChar
open scoped Classical
noncomputable section
variable {J : Type*} [Fintype J] {p : ℕ} [NeZero p]

/-- Orthogonality of a faithful additive character on a Cartesian
power of the residue ring. -/
theorem product_orthogonality (χ : AddChar (ZMod p) ℂ) (inj : Function.Injective χ)
    (v : J→ZMod p) :
    ∑ ξ, χ (v ⬝ᵥ ξ) = if v=0 then (p:ℂ)^Fintype.card J else 0 := by
  classical
  have line (a : ZMod p) : ∑ b, χ (a*b) = if a=0 then (p:ℂ) else 0 := by
    by_cases h : a=0
    · simp [h,ZMod.card]
    · rw [if_neg h]
      change ∑ b, (χ.mulShift a) b = 0
      apply (χ.mulShift a).sum_eq_zero_iff_ne_zero.mpr
      intro trivial
      apply h
      apply inj
      have atOne := DFunLike.congr_fun trivial (1:ZMod p)
      simpa [mulShift_apply] using atOne
  have prodχ (ξ : J→ZMod p) : χ (v ⬝ᵥ ξ) = ∏ j, χ (v j*ξ j) := by
    change χ.toMonoidHom (∏ j, Multiplicative.ofAdd (v j*ξ j))=_
    rw [map_prod]
    rfl
  simp only [prodχ]
  rw [←Fintype.prod_sum (fun (j : J) (b : ZMod p) => χ (v j*b))]
  simp only [line]
  split_ifs with h
  · simp [h]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ j)
    exact if_neg (show v j ≠ 0 from hj)

theorem product_inversion (χ : AddChar (ZMod p) ℂ) (inj : Function.Injective χ)
    (f : (J→ZMod p)→ℂ) (x : J→ZMod p) :
    ∑ ξ, (∑ y, f y*χ (-(y ⬝ᵥ ξ)))*χ (x ⬝ᵥ ξ) = (p:ℂ)^Fintype.card J*f x := by
  classical
  simp only [sum_mul,mul_assoc,←map_add_eq_mul,←sub_eq_neg_add,←sub_dotProduct]
  rw [sum_comm]
  simp only [←mul_sum,product_orthogonality χ inj,sub_eq_zero,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  ring

end
end Oddtown
