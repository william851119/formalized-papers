import ConvexHoles.TowerGenerators
import ConvexHoles.TowerConstants
import Mathlib.NumberTheory.FunctionField

namespace ConvexHoles.Tower
open scoped WithZero Classical
noncomputable section

/-- The field, its last coordinate and its distinguished pole at each
stage of the binary Garcia–Stichtenoth tower. The index counts quadratic
extensions above the rational function field. -/
structure Level (k : ℕ) where
  carrier : Type
  [field : Field carrier]
  [charTwo : CharP carrier 2]
  x : carrier
  infinity : Valuation carrier ℤᵐ⁰
  simple : infinity x=WithZero.exp (1:ℤ)
  binary : BinaryResidues infinity
  split : SplitEvaluations k x
  generators : Generators split

attribute [instance] Level.field Level.charTwo

def base : Level 0 where
  carrier := RatFunc (ZMod 2)
  x := RatFunc.X
  infinity := RatFunc.inftyValuation (ZMod 2)
  simple := RatFunc.inftyValuation.X _
  binary := rational_infinity_binary
  split := firstEvaluations
  generators := baseGenerators

def Level.next {k : ℕ} (L : Level k) : Level (k+1) := by
  letI : Fact (Irreducible (stepPolynomial L.x)) :=
    ⟨stepPolynomial_irreducible L.infinity L.simple⟩
  letI : CharP (AdjoinRoot (stepPolynomial L.x)) 2 :=
    charP_of_injective_ringHom (AdjoinRoot.of (stepPolynomial L.x)).injective 2
  exact
    { carrier := AdjoinRoot (stepPolynomial L.x)
      x := AdjoinRoot.root _ / AdjoinRoot.of _ L.x
      infinity := nextPole L.infinity L.simple
      simple := nextPole_x L.infinity L.simple
      binary := next_infinity_binary L.infinity L.simple L.binary
      split := extendEvaluations L.split
      generators := L.generators.next }

def level : (k : ℕ) → Level k
  | 0 => base
  | k+1 => (level k).next

instance levelAlgebra (k : ℕ) : Algebra (ZMod 2) (level k).carrier :=
  ZMod.algebra _ 2

theorem infinity_residue_card (k : ℕ) :
    Nat.card (IsLocalRing.ResidueField (level k).infinity.valuationSubring)=2 :=
  cardinal_at_binary_place _ (level k).binary

theorem level_full_constants (k : ℕ) {x : (level k).carrier}
    (algebraic : IsIntegral (ZMod 2) x) : x=0 ∨ x=1 :=
  full_constants _ (level k).binary algebraic

/-- At XN95 level k+2, 3·2^k distinct places have residue field F₄.
Their construction starts at nonzero residues of x₁. -/
theorem split_places (k : ℕ) :
    ∃ P : Branch k ↪ ValuationSubring (level (k+1)).carrier,
      Nat.card (Branch k)=3*2^k ∧
      ∀ b, P b≠(level (k+1)).infinity.valuationSubring ∧
        Nonempty (IsLocalRing.ResidueField (P b) ≃+* Constants) := by
  letI : Fintype Constants := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<roots.card by rw [card_roots]; decide)
  obtain ⟨different,residues⟩ := (level (k+1)).generators.quadratic_places ⟨z,hz⟩
  refine ⟨⟨_,different⟩,by rw [Nat.card_eq_fintype_card,card_branches],fun b => ⟨?_,residues b⟩⟩
  let L := level (k+1)
  let a := chooseFirst (⟨z,hz⟩ : ↥roots) b
  have regular : L.x∈place (L.split.atBranch a) :=
    (mem_place_iff _ _).mpr ⟨_,L.split.coordinate a⟩
  intro same
  change place (L.split.atBranch a) = L.infinity.valuationSubring at same
  rw [same,Valuation.mem_valuationSubring_iff,L.simple] at regular
  have h : WithZero.exp (0:ℤ)<WithZero.exp (1:ℤ) := WithZero.exp_lt_exp.mpr (by decide)
  exact (not_le.mpr (by simpa using h)) regular

end
end ConvexHoles.Tower
