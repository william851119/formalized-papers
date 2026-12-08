import TightJoints.Curves.Basic

namespace TightJoints.Curves

open Finset
variable {R : Type*} [CommRing R] {d : ℕ}

def monomialValue (x : Fin d → R) (a : Fin d →₀ ℕ) : R := ∏ i, x i ^ a i

@[simp] theorem monomialValue_zero (x : Fin d → R) : monomialValue x 0 = 1 := by
  simp [monomialValue]

@[simp] theorem monomialValue_step (x : Fin d → R) (a : Fin d →₀ ℕ) (i : Fin d) :
    monomialValue x (a + Finsupp.single i 1) = monomialValue x a * x i := by
  classical
  simp only [monomialValue, Finsupp.coe_add, Pi.add_apply, pow_add, prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
  · simp

/-- Multiplying k first-order approximations raises the error to order k+1. -/
theorem monomial_leading (m : Ideal R) (x y : Fin d → R)
    (hx : ∀ i, x i ∈ m) (hy : ∀ i, y i ∈ m) (error : ∀ i, x i - y i ∈ m^2)
    (a : Fin d →₀ ℕ) :
    monomialValue x a ∈ m ^ a.degree ∧ monomialValue y a ∈ m ^ a.degree ∧
      monomialValue x a - monomialValue y a ∈ m ^ (a.degree+1) := by
  classical
  by_cases zero : a=0
  · simp [zero]
  obtain ⟨i, nz⟩ : ∃ i, a i ≠ 0 := by contrapose! zero; ext i; exact zero i
  let b := a - Finsupp.single i 1
  have eq : b + Finsupp.single i 1 = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have deg : b.degree + 1 = a.degree := by simpa using congrArg Finsupp.degree eq
  obtain ⟨bx, by', bd⟩ := monomial_leading m x y hx hy error b
  rw [← deg, ← eq, monomialValue_step, monomialValue_step]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ]; exact Ideal.mul_mem_mul bx (hx i)
  · rw [pow_succ]; exact Ideal.mul_mem_mul by' (hy i)
  · have diff : monomialValue x b * x i - monomialValue y b * y i =
        (monomialValue x b - monomialValue y b) * x i + monomialValue y b * (x i-y i) := by ring
    rw [diff]
    apply Ideal.add_mem
    · rw [pow_succ]; exact Ideal.mul_mem_mul bd (hx i)
    · rw [show b.degree+1+1 = b.degree+2 by omega, pow_add]
      exact Ideal.mul_mem_mul by' (error i)
termination_by a.degree
decreasing_by
  have eq : (a - Finsupp.single i 1) + Finsupp.single i 1 = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have deg : (a - Finsupp.single i 1).degree + 1 = a.degree := by
    simpa using congrArg Finsupp.degree eq
  omega

end TightJoints.Curves
