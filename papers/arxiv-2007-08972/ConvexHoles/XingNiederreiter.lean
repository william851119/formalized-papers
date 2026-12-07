import ConvexHoles.Intrinsic.DvrRiemannRoch
import ConvexHoles.Intrinsic.TowerSequence
import ConvexHoles.ConcretePlaceModel
import ConvexHoles.TowerGenusStep
import ConvexHoles.RationalExamples
namespace ConvexHoles.Tower
open FunctionField Module
open scoped Classical WithZero
noncomputable section

/-- Genus of the actual binary Garcia–Stichtenoth tower at the level
used to construct the evaluation places. -/
theorem concrete_tower_genus (k : ℕ) :
    (FunctionField.genus BitField (level (k+1)).carrier:ℝ)≤
      6*2^k-4*Real.sqrt (2*(2:ℝ)^k)+1 := by
  let g n := FunctionField.genus BitField (level n).carrier
  have rational : g 0=0 := by
    let a : Algebra BitField (RatFunc BitField) := levelAlgebra 0
    change @FunctionField.genus BitField (RatFunc BitField) _ _ a=0
    rw [Subsingleton.elim a (RatFunc.instAlgebraOfPolynomial BitField BitField)]
    exact rational_intrinsic_genus
  have initial : actualPlaceTree.degree 0 (concretePlaceModel.infinity 0)=1 := by
    change Nat.log 2 (Nat.card (IsLocalRing.ResidueField (level 0).infinity.valuationSubring))=1
    rw [infinity_residue_card]
    decide
  letI (n : ℕ) (D : TowerPlaces n →₀ ℤ) :
      FiniteDimensional BitField (divisorSpace (concretePlaceModel.v n) D) := dvr_space_dimension D
  exact concretePlaceModel.genus_at_sequence_level g rational initial
    (fun _ => dvr_large_divisor) (fun _ => dvr_poles_finite) k

/-- Every dimension up to the exact number of selected degree-two places
has a genuine binary sequence with the quantitative tower quality bound. -/
theorem concrete_sequence_bounds : TowerSequenceBounds := by
  intro k s pos room
  have bound := concrete_tower_genus k
  by_cases small : s≤1
  · obtain ⟨X,good⟩ := rational_zero_sequence s pos (by omega)
    refine ⟨0,X,good,?_⟩
    have a : 0≤(FunctionField.genus BitField (level (k+1)).carrier:ℝ) := by positivity
    have b : 0≤(s:ℝ) := by positivity
    push_cast
    linarith
  · obtain ⟨X,good⟩ := tower_sequences_genus k s (by omega) room
    refine ⟨_,X,good,?_⟩
    push_cast
    linarith

/-- Xing and Niederreiter, Theorem 3, specialized to binary sequences. -/
theorem xing_niederreiter (s : ℕ) (hs : 0<s) :
    ∃ (t : ℕ) (X : BinaryExpansion s), ExactSequence X t ∧
      (t:ℝ)≤5*s-8*Real.sqrt (((s:ℝ)-1)/3)-3 :=
  xing_niederreiter_from_tower concrete_sequence_bounds rational_zero_sequence s hs

/-- The sharper quality in infinitely many dimensions, used by the
paragraph following the convex-holes paper's main theorem. -/
theorem xing_niederreiter_infinitely_many :
    ∀ B : ℕ, ∃ (s t : ℕ) (X : BinaryExpansion s),B<s ∧ t<3*s ∧ ExactSequence X t :=
  infinitely_many_from_tower concrete_sequence_bounds

end
end ConvexHoles.Tower
