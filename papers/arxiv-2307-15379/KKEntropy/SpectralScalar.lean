import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace KKEntropy
open Finset

private theorem pair_terms (x y : ℝ) : 0 ≤ 3*x^4*y^2-2*x^3*y^3+3*x^2*y^4 := by
  nlinarith only [sq_nonneg (x^2*y-x*y^2),sq_nonneg (x^2*y),sq_nonneg (x*y^2)]

private theorem sum_fourth_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i∈s,f i^4) ≤ (∑ i∈s,f i^2)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  have h := single_le_sum (f:=fun j => f j^2) (fun j _ => sq_nonneg _) hi
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (f i))]

/-- Adding one eigenvalue gives the pair terms in the paper's expansion. -/
theorem mixed_eigenvalue_terms {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    ∑ i∈s,(3*x^4*f i^2-2*x^3*f i^3+3*x^2*f i^4) ≤
    (x^2+∑ i∈s,f i^2)^3-(x^3+∑ i∈s,f i^3)^2-
       ((∑ i∈s,f i^2)^3-(∑ i∈s,f i^3)^2) := by
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left (sum_fourth_le s f) (sq_nonneg x)]

theorem cube_sum_sq_le_square_sum_cube {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i∈s,f i^3)^2 ≤ (∑ i∈s,f i^2)^3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have h := (sum_nonneg (s:=s) (fun j _ => pair_terms (f i) (f j))).trans (mixed_eigenvalue_terms s f (f i))
    linarith

end KKEntropy
