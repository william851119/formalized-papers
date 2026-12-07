import ConvexHoles.ActualPlaceTree
import ConvexHoles.BinaryPlaces
import ConvexHoles.TowerZeroBranches
import ConvexHoles.TowerPath

namespace ConvexHoles.Tower
set_option backward.isDefEq.respectTransparency false
open WithZero
open scoped WithZero Classical
noncomputable section

abbrev TowerPlaces (n : ℕ) := DiscretePlaces (level n).carrier

def placeOfNormalized {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (onto : Function.Surjective v) :
    DiscretePlaces K := ⟨v.valuationSubring,dvr_of_onto onto⟩

theorem normalize_placeOfNormalized {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (onto : Function.Surjective v) : normalizedValuation (placeOfNormalized v onto).1 = v :=
  normalized_valuation_unique ((IsDiscreteValuationRing.maximalIdeal (placeOfNormalized v onto).1).valuation_surjective (K:=K))
    onto (normalizedValuation_ring _)

def infinityPlace (n : ℕ) : TowerPlaces n := placeOfNormalized (level n).infinity (infinity_onto n)

theorem zero_onto (n : ℕ) : Function.Surjective (binaryVal (zeroExpansion n).hom) := by
  obtain ⟨a,e⟩ := (zeroExpansion n).parameter
  apply valuation_onto (u:=a)
  change Valued.v ((zeroExpansion n).hom a)=_
  rw [e]
  simpa using LaurentSeries.valuation_X_pow BitField 1

def zeroPlace (n : ℕ) : TowerPlaces n := placeOfNormalized (binaryVal (zeroExpansion n).hom) (zero_onto n)

def escapePlace (n : ℕ) : TowerPlaces (n+1) :=
  placeOfNormalized (binaryVal ((zeroExpansion n).childHom true))
    (valuation_onto ((distinct_zero_children n).2.2.2.choose_spec true))

theorem zero_parent (n : ℕ) : actualPlaceTree.parent n (zeroPlace (n+1))=zeroPlace n := by
  apply Subtype.ext
  ext a
  change binaryVal ((zeroExpansion n).childHom false) ((level n).nextBase a) ≤ 1 ↔ _
  exact (congrArg (fun t : ℤᵐ⁰ => t ≤ 1) ((distinct_zero_children n).2.2.1 false a)).to_iff

theorem escape_parent (n : ℕ) : actualPlaceTree.parent n (escapePlace n)=zeroPlace n := by
  apply Subtype.ext
  ext a
  change binaryVal ((zeroExpansion n).childHom true) ((level n).nextBase a) ≤ 1 ↔ _
  exact (congrArg (fun t : ℤᵐ⁰ => t ≤ 1) ((distinct_zero_children n).2.2.1 true a)).to_iff

theorem infinity_parent (n : ℕ) : actualPlaceTree.parent n (infinityPlace (n+1))=infinityPlace n := by
  apply Subtype.ext
  ext a
  change nextPole (level n).infinity (level n).simple ((level n).nextBase a) ≤ 1 ↔ (level n).infinity a ≤ 1
  exact ((congrArg (fun t : ℤᵐ⁰ => t ≤ 1) (nextPole_base (level n).infinity (level n).simple a)).to_iff).trans
    (pow_le_one_iff_of_nonneg zero_le' (by decide))

theorem zero_root (n : ℕ) : normalizedValuation (zeroPlace (n+1)).1 (level n).nextRoot < 1 := by
  rw [zeroPlace,normalize_placeOfNormalized]
  exact (zero_child_residues (zeroExpansion n)).1

theorem escape_root (n : ℕ) : normalizedValuation (escapePlace n).1 ((level n).nextRoot+(1:(level n).next.carrier))<1 := by
  have h := (zero_child_residues (zeroExpansion n)).2
  change binaryVal ((zeroExpansion n).childHom true) ((level n).nextRoot-(1:(level n).next.carrier))<1 at h
  rw [escapePlace,normalize_placeOfNormalized,←CharTwo.sub_eq_add]
  exact h

theorem zero_degree : actualPlaceTree.degree 0 (zeroPlace 0)=1 := by
  change Nat.log 2 (Nat.card (IsLocalRing.ResidueField (binaryVal (zeroExpansion 0).hom).valuationSubring))=1
  rw [cardinal_at_binary_place _ (residues_of_binary_expansion _)]
  decide

theorem normalized_base_zero : normalizedValuation (zeroPlace 0).1 (level 0).x=exp (-1:ℤ) := by
  rw [zeroPlace,normalize_placeOfNormalized]
  change Valued.v (baseZero.hom base.x)=_
  rw [baseZero.evaluate]
  simpa [baseZero] using LaurentSeries.valuation_X_pow BitField 1

end
end ConvexHoles.Tower
