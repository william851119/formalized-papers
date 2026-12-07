import ConvexHoles.TowerSeries
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace ConvexHoles.Tower
open Polynomial
noncomputable section

/-- Expansion of a binary polynomial at a constant a of the quadratic
constant extension, in the parameter T = x₁−a. -/
def polynomialAt (a : Constants) : (ZMod 2)[X] →+* Series :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((algEquivAevalXAddC a).toRingEquiv.toRingHom.comp
      (Polynomial.mapRingHom (algebraMap (ZMod 2) Constants)))

theorem polynomialAt_injective (a : Constants) : Function.Injective (polynomialAt a) :=
  (Polynomial.coe_injective Constants).comp ((algEquivAevalXAddC a).injective.comp
    (Polynomial.map_injective (algebraMap (ZMod 2) Constants) (algebraMap (ZMod 2) Constants).injective))

@[simp] theorem polynomialAt_X (a : Constants) :
    polynomialAt a Polynomial.X = PowerSeries.C a + PowerSeries.X := by
  simp [polynomialAt,algEquivAevalXAddC_apply,add_comm]

def rationalAt (a : Constants) : RatFunc (ZMod 2) →+* FractionRing Series :=
  RatFunc.liftRingHom ((algebraMap Series (FractionRing Series)).comp (polynomialAt a))
    (fun _ h => map_mem_nonZeroDivisors ((algebraMap Series (FractionRing Series)).comp (polynomialAt a))
      ((IsFractionRing.injective Series (FractionRing Series)).comp (polynomialAt_injective a)) h)

@[simp] theorem rationalAt_X (a : Constants) : rationalAt a RatFunc.X =
    algebraMap Series (FractionRing Series) (PowerSeries.C a + PowerSeries.X) := by
  change rationalAt a (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Polynomial.X)=_
  rw [rationalAt,RatFunc.liftRingHom_algebraMap,RingHom.comp_apply,polynomialAt_X]

end
end ConvexHoles.Tower
