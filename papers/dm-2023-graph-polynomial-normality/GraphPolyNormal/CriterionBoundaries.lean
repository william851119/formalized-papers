import GraphPolyNormal.MonicCriterion
import GraphPolyNormal.Normal

namespace GraphPolyNormal
open Polynomial Finset Filter Asymptotics
noncomputable section

/-- The coefficient index of the least nonzero term recovers the count
in Theorem 1.1 for a split polynomial. -/
theorem nonzeroCount_from_degrees (P : ℝ[X]) : nonzeroCount P=P.natDegree-P.natTrailingDegree := by
  rw [nonzeroCount,rootMultiplicity_eq_natTrailingDegree']

/-- Testing the zero-denominator interpretation of the little-o condition
in Theorems 1.1 and 4.1. -/
theorem monomial_boundary :
    let P : ℕ→ℝ[X] := fun n=>X^n
    (∀n,(P n).Monic ∧ (P n).Splits ∧ nonzeroCount (P n)=0) ∧
    (∀n k,∃a:ℕ,(P n).coeff k=a) ∧
    ((fun n=>(P n).coeff ((P n).natDegree-1)) =o[atTop] fun n=>(nonzeroCount (P n):ℝ)^2) ∧
    ¬Normal P := by
  dsimp only
  refine ⟨fun n=>⟨monic_X_pow n,Splits.X_pow n,by simp [nonzeroCount_from_degrees,natTrailingDegree_X_pow]⟩,
    ?_,?_,?_⟩
  · intro n k
    by_cases eq : n=k
    · exact ⟨1,by simp [coeff_X_pow,eq]⟩
    · exact ⟨0,by simp [coeff_X_pow,Ne.symm eq]⟩
  · apply (Asymptotics.isLittleO_zero _ _).congr' _ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [coeff_X_pow,show n-1≠n by omega]
  · intro h
    obtain ⟨n,hn⟩ := h.1.exists
    simp [variance,mean,mass,support_X_pow,coeff_X_pow] at hn

/-- With a merely padded coefficient index, even a constant row could satisfy
the growth test printed in Theorem 3.1. -/
theorem padded_degree_boundary :
    (∀n k:ℕ,∃a:ℕ,(1:ℝ[X]).coeff k=a ∧ (n<k → a=0)) ∧
    (fun _ : ℕ=>(1:ℝ[X]).coeff 1) =o[atTop] (fun n : ℕ=>(n:ℝ)^2) ∧
    ¬Normal (fun _=>1) := by
  refine ⟨?_,?_,?_⟩
  · intro n k
    by_cases h : k=0
    · subst k; exact ⟨1,by simp,by omega⟩
    · exact ⟨0,by simp [coeff_one,h],fun _=>rfl⟩
  · rw [show (1:ℝ[X]).coeff 1=0 by simp [coeff_one]]
    exact Asymptotics.isLittleO_zero _ _
  · intro h
    obtain ⟨n,hn⟩ := h.1.exists
    have supp : (1:ℝ[X]).support={0} := by simpa only [pow_zero] using (support_X_pow (R:=ℝ) 0)
    simp [variance,mean,mass,supp] at hn

end
end GraphPolyNormal
