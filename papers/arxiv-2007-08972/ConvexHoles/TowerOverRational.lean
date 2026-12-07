import ConvexHoles.TowerFibers
import ConvexHoles.TowerPath
import Mathlib.FieldTheory.SeparableDegree

namespace ConvexHoles.Tower
set_option backward.isDefEq.respectTransparency false
open scoped Polynomial RatFunc
noncomputable section

/-- Embed the same initial rational field at every level. -/
def rationalMap : (n : ℕ) → (RatFunc (ZMod 2) →+* (level n).carrier)
  | 0 => RingHom.id _
  | n+1 => (level n).nextBase.comp (rationalMap n)

instance rationalAlgebra (n : ℕ) : Algebra (RatFunc (ZMod 2)) (level n).carrier :=
  (rationalMap n).toAlgebra

instance polynomialAlgebra (n : ℕ) : Algebra (Polynomial (ZMod 2)) (level n).carrier :=
  ((rationalMap n).comp (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).toAlgebra

instance polynomialRatTower (n : ℕ) : IsScalarTower (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (level n).carrier :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance binaryPolyTower (n : ℕ) : IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) (level n).carrier := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  fin_cases c <;> simp [map_zero,map_one]

/-- The concrete tower consists of separable function fields over its
original rational coordinate, not merely abstract finite fields of functions. -/
theorem finite_separable_levels (n : ℕ) :
    FunctionField (ZMod 2) (level n).carrier ∧ Algebra.IsSeparable (RatFunc (ZMod 2)) (level n).carrier := by
  induction n with
  | zero =>
    change FiniteDimensional (RatFunc (ZMod 2)) (RatFunc (ZMod 2)) ∧ Algebra.IsSeparable (RatFunc (ZMod 2)) (RatFunc (ZMod 2))
    exact ⟨inferInstance,inferInstance⟩
  | succ n ih =>
    let K := (level n).carrier
    let x := (level n).x
    letI : Fact (Irreducible (stepPolynomial x)) := ⟨stepPolynomial_irreducible (level n).infinity (level n).simple⟩
    letI : Algebra K (level (n+1)).carrier := AdjoinRoot.instAlgebra (stepPolynomial x)
    letI : IsScalarTower (RatFunc (ZMod 2)) K (level (n+1)).carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : FiniteDimensional (RatFunc (ZMod 2)) K := ih.1
    letI : Algebra.IsSeparable (RatFunc (ZMod 2)) K := ih.2
    letI : FiniteDimensional K (level (n+1)).carrier := Module.Finite.of_basis
      (AdjoinRoot.powerBasis (Fact.out : Irreducible (stepPolynomial x)).ne_zero).basis
    letI : Algebra.IsSeparable K (level (n+1)).carrier := step_field_separable x
    exact ⟨Module.Finite.trans K _,Algebra.IsSeparable.trans _ K _⟩

instance levelFunctionField (n : ℕ) : FunctionField (ZMod 2) (level n).carrier := (finite_separable_levels n).1
instance levelSeparable (n : ℕ) : Algebra.IsSeparable (RatFunc (ZMod 2)) (level n).carrier := (finite_separable_levels n).2

end
end ConvexHoles.Tower
