import ConvexHoles.BinaryTower
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

namespace ConvexHoles.Tower
open Polynomial Ideal Module
open scoped Classical CharTwo
noncomputable section

variable {K : Type} [Field K] [CharP K 2]

theorem step_separable (x : K) : (stepPolynomial x).Separable := by
  simp [Polynomial.separable_def,stepPolynomial,derivative_pow,CharTwo.two_eq_zero]
  exact isCoprime_one_right

theorem step_field_separable (x : K) [Fact (Irreducible (stepPolynomial x))] :
    Algebra.IsSeparable K (AdjoinRoot (stepPolynomial x)) := by
  have hz : IsSeparable K (AdjoinRoot.root (stepPolynomial x)) :=
    (step_separable x).of_dvd (minpoly.dvd K _ (AdjoinRoot.eval₂_root _))
  constructor
  intro y
  obtain ⟨a,b,rfl⟩ := pair_coordinates x y
  let C := separableClosure K (AdjoinRoot (stepPolynomial x))
  exact C.add_mem (C.algebraMap_mem a) (C.mul_mem (C.algebraMap_mem b) hz)

theorem step_finrank (x : K) [Fact (Irreducible (stepPolynomial x))] :
    Module.finrank K (AdjoinRoot (stepPolynomial x))=2 := by
  have nz := (Fact.out : Irreducible (stepPolynomial x)).ne_zero
  exact (AdjoinRoot.powerBasis nz).finrank.trans ((AdjoinRoot.powerBasis_dim nz).trans (stepPolynomial_degree x))

local instance stepFinite (x : K) [Fact (Irreducible (stepPolynomial x))] :
    FiniteDimensional K (AdjoinRoot (stepPolynomial x)) := Module.Finite.of_basis
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (stepPolynomial x)).ne_zero).basis

attribute [local instance] step_field_separable

local instance stepDedekind (x : K) [Fact (Irreducible (stepPolynomial x))]
    (R : ValuationSubring K) [IsDiscreteValuationRing R] :
    IsDedekindDomain (integralClosure R (AdjoinRoot (stepPolynomial x))) :=
  integralClosure.isDedekindDomain R K _

/-- In the integral closure of a base-place DVR, the primes listed here
are all extensions of its maximal ideal. The sum of e·f for the actual
quadratic tower step equals two. -/
theorem step_fiber_sum (x : K) [Fact (Irreducible (stepPolynomial x))]
    (R : ValuationSubring K) [IsDiscreteValuationRing R] :
    let S := integralClosure R (AdjoinRoot (stepPolynomial x))
    let p := IsLocalRing.maximalIdeal R
    ∑ P ∈ primesOverFinset p S, Ideal.ramificationIdx p P * p.inertiaDeg P = 2 := by
  let L := AdjoinRoot (stepPolynomial x)
  let S := integralClosure R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  have nz : IsLocalRing.maximalIdeal R ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  exact (Ideal.sum_ramification_inertia S K L nz).trans (step_finrank x)

end
end ConvexHoles.Tower
