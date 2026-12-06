import Spread.Restrictions
import Spread.AffineCoordinates
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Polynomial.Taylor

namespace Spread
open MvPolynomial Kakeya
open scoped Classical
noncomputable section
variable {σ F : Type*} [Field F]

/-- Definition 2.1. The coefficient of the increment monomial is the Hasse derivative. -/
abbrev hasseDerivative (i : σ →₀ ℕ) : Poly σ F →ₗ[F] Poly σ F := hasse i

theorem hasse_expansion (f : Poly σ F) :
    expansion f = ∑ i ∈ (expansion f).support, monomial i (hasseDerivative i f) :=
  taylor_identity f

/-- Definition 2.2. The empty support of the translated zero polynomial has infimum infinity. -/
def multiplicity (f : Poly σ F) (p : σ → F) : WithTop ℕ :=
  (shift p f).support.inf fun m ↦ (m.degree : WithTop ℕ)

theorem le_multiplicity (f : Poly σ F) (p : σ → F) (n : ℕ) :
    (n : WithTop ℕ) ≤ multiplicity f p ↔ Vanishes n p f := by
  rw [multiplicity,Finset.le_inf_iff]
  constructor
  · intro h i hi
    rw [eval_hasse]
    by_contra nz
    have le := h i (mem_support_iff.mpr nz)
    exact hi.not_ge (WithTop.coe_le_coe.mp le)
  · intro h i hi
    apply WithTop.coe_le_coe.mpr
    by_contra! low
    have zero := h i low
    rw [eval_hasse] at zero
    exact mem_support_iff.mp hi zero

@[simp] theorem multiplicity_zero (p : σ → F) : multiplicity (0 : Poly σ F) p = ⊤ := by
  simp [multiplicity]

/-- Definition 2.4. An identically zero restriction has infinite order. -/
def lineMultiplicity (f : Poly σ F) (a b : σ → F) (t : F) : WithTop ℕ :=
  if lineRestriction a b f = 0 then ⊤ else (lineRestriction a b f).rootMultiplicity t

theorem le_lineMultiplicity (f : Poly σ F) (a b : σ → F) (t : F) (n : ℕ) :
    (n : WithTop ℕ) ≤ lineMultiplicity f a b t ↔ (Polynomial.X-Polynomial.C t)^n ∣ lineRestriction a b f := by
  classical
  by_cases h : lineRestriction a b f=0
  · simp [lineMultiplicity,h]
  · simp [lineMultiplicity,h,Polynomial.le_rootMultiplicity_iff h]

/-- The finite thresholds agree with the Hasse-derivative definition on the parameter line. -/
theorem lineMultiplicity_hasse (f : Poly σ F) (a b : σ → F) (t : F) (n : ℕ) :
    (n : WithTop ℕ) ≤ lineMultiplicity f a b t ↔
      ∀ k < n, ((Polynomial.hasseDeriv k (lineRestriction a b f)).eval t) = 0 := by
  rw [le_lineMultiplicity, ← map_dvd_iff (Polynomial.taylorEquiv t), map_pow]
  have hx : Polynomial.taylorEquiv t (Polynomial.X - Polynomial.C t) = Polynomial.X := by
    change Polynomial.taylor t (Polynomial.X - Polynomial.C t) = Polynomial.X
    rw [map_sub,Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]
  rw [hx,Polynomial.X_pow_dvd_iff]
  change (∀ k < n, (Polynomial.taylor t (lineRestriction a b f)).coeff k = 0) ↔ _
  simp only [Polynomial.taylor_coeff]

/-- Proposition 2.6 with the extended-valued sum of multiplicities at distinct points. -/
theorem proposition_two_six [Fintype σ] (f : Poly σ F) (a b : σ → F) (T : Finset F)
    (large : (f.totalDegree : WithTop ℕ) < ∑ t ∈ T, lineMultiplicity f a b t) :
    lineRestriction a b f = 0 := by
  by_contra nonzero
  let m := (lineRestriction a b f).rootMultiplicity
  have finite_sum : ∑ t ∈ T, lineMultiplicity f a b t = ((∑ t ∈ T, m t : ℕ) : WithTop ℕ) := by
    simp [lineMultiplicity,nonzero,m]
  rw [finite_sum] at large
  have degree : f.totalDegree < ∑ t ∈ T, m t := WithTop.coe_lt_coe.mp large
  exact nonzero (line_zero_of_orders a b f T m
    (fun t _ ↦ (Polynomial.le_rootMultiplicity_iff nonzero).mp le_rfl) degree)

end
end Spread
