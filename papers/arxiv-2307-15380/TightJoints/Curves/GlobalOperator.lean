import TightJoints.Curves.Basic
import Mathlib.Data.Fin.VecNotation

namespace TightJoints.Curves.Parabola

open MvPolynomial
noncomputable section

/-- The usual polynomial parametrization (t,t²), including its formal generic point. -/
def parametrization : Ambient 2 ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval ![Polynomial.X, Polynomial.X ^ 2]

def equation : Ambient 2 ℚ := X 1 - X 0 ^ 2

theorem equation_zero : parametrization equation = 0 := by
  simp [equation, parametrization]

theorem prime_ideal : (RingHom.ker parametrization).IsPrime := RingHom.ker_isPrime _

/-- At the origin the tangent is horizontal. The order-one Hasse operator
in that direction gives -2t when it acts on the equation y-x². -/
theorem derivative_restrict :
    parametrization (Kakeya.hasse (Finsupp.single (0 : Fin 2) 1) equation) =
      -(2 * Polynomial.X) := by
  let i : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have h1 : ¬ i ≤ Finsupp.single 1 1 := fun le => by
    have := le 0
    simp [i] at this
  have h0 : i ≤ Finsupp.single 0 2 := Finsupp.single_le_single.mpr (by decide)
  have x2 : (X 0 : Ambient 2 ℚ)^2 = monomial (Finsupp.single 0 2) 1 := by
    rw [X, monomial_pow]
    simp
  change parametrization (Kakeya.hasse i (X 1 - X 0 ^ 2)) = _
  rw [map_sub, x2, show (X 1 : Ambient 2 ℚ) = monomial (Finsupp.single 1 1) 1 from rfl,
    Kakeya.hasse_monomial, Kakeya.hasse_monomial, if_neg h1, if_pos h0]
  simp [Fin.prod_univ_two, i, parametrization]
  ring

/-- The global ideal-preservation clause of Definition 2.10 already fails
at order one for the horizontal tangent of this smooth curve. -/
theorem not_global_first_derivative :
    ¬ ∃ c : ℚ, ∀ f : Ambient 2 ℚ, parametrization f = 0 →
      parametrization (Kakeya.hasse (Finsupp.single (0 : Fin 2) 1) f + c • f) = 0 := by
  rintro ⟨c, h⟩
  have eq := h equation equation_zero
  rw [map_add, map_smul, equation_zero, smul_zero, add_zero, derivative_restrict] at eq
  simp at eq

/-- The corrected pointwise operator is the coefficient of the pullback
to the curve in its local coordinate t. -/
theorem local_coeff_zero {f : Ambient 2 ℚ} (vanishes : parametrization f = 0) (n : ℕ) :
    (parametrization f).coeff n = 0 := by simp [vanishes]

end
end TightJoints.Curves.Parabola
