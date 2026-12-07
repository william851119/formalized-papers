import ConvexHoles.TowerOrders
import ConvexHoles.TowerStep
import Mathlib.Algebra.Polynomial.SpecificDegree

namespace ConvexHoles.Tower
open Polynomial
open scoped WithZero
noncomputable section

variable {K : Type} [Field K]

@[simp] theorem stepPolynomial_degree (x : K) : (stepPolynomial x).natDegree=2 := by
  rw [stepPolynomial,natDegree_sub_C,natDegree_add_eq_left_of_natDegree_lt (by simp)]
  simp

/-- A hypothetical root would have pole order 3/2 at the simple pole. -/
theorem stepPolynomial_irreducible (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=WithZero.exp (1:ℤ)) :
    Irreducible (stepPolynomial x) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp)
  intro z hz
  have step : TowerStep x z := by
    simpa [IsRoot,stepPolynomial,TowerStep,sub_eq_zero] using hz
  have hp : 1<v x := by rw [simple,←WithZero.exp_zero (M:=ℤ),WithZero.exp_lt_exp]; decide
  have h := (tower_pole_order v step hp).1
  rw [simple,WithZero.log_exp] at h
  omega

end
end ConvexHoles.Tower
