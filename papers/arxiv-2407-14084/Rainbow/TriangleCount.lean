import Rainbow.Factors
import Rainbow.Triangles
import Mathlib.SetTheory.Cardinal.Finite

namespace Rainbow.Counting

variable {V : Type u}

/-- One triangle for each unordered set of three vertices spanning all three colors. -/
abbrev UnorderedTriangles (g : Graph V) := {s : V → Prop // IsRainbow g s}

private def forgetRoot (g : Graph V) (t : (x : V) × Rooted g x) : UnorderedTriangles g :=
  ⟨vertices t.1 t.2.val.1 t.2.val.2, ordered_isRainbow t.2.property⟩

private theorem forgetRoot_injective (g : Graph V) :
    ∀ p q, forgetRoot g p = forgetRoot g q → p = q := by
  rintro ⟨x, ⟨⟨y, z⟩, hp⟩⟩ ⟨a, ⟨⟨b, c⟩, hq⟩⟩ h
  have hs : vertices x y z = vertices a b c := congrArg Subtype.val h
  obtain ⟨i, j, k, _, _, unique⟩ := exists_unique_orientation (ordered_isRainbow hp)
  obtain ⟨rfl, rfl, rfl⟩ := unique x y z rfl hp
  obtain ⟨rfl, rfl, rfl⟩ := unique a b c hs hq
  rfl

private theorem forgetRoot_surjective (g : Graph V) (s : UnorderedTriangles g) :
    ∃ p, forgetRoot g p = s := by
  obtain ⟨x, y, z, h, tri, _⟩ := exists_unique_orientation s.property
  exact ⟨⟨x, ⟨(y, z), tri⟩⟩, Subtype.ext h.symm⟩

/-- The color-opposite labels in Section 2.1 identify the rooted triples with
the unordered triangles that enter the count in Theorem 1.1. -/
noncomputable def rootedTriangleEquiv (g : Graph V) :
    ((x : V) × Rooted g x) ≃ UnorderedTriangles g :=
  Equiv.ofBijective (forgetRoot g)
    ⟨fun {_ _} h => forgetRoot_injective g _ _ h, forgetRoot_surjective g⟩

open scoped BigOperators

theorem sum_rooted_eq_triangles [Fintype V] (g : Graph V) :
    (∑ x : V, Nat.card (Rooted g x)) = Nat.card (UnorderedTriangles g) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (rootedTriangleEquiv g)

/-- Each triangle rooted at x has a blue edge from x to its second vertex. -/
theorem rooted_eq_zero_of_blueDegree_eq_zero [Fintype V] (g : Graph V) (x : V)
    (h : Nat.card (Neighbors g x .blue) = 0) : Nat.card (Rooted g x) = 0 := by
  letI : IsEmpty (Rooted g x) := ⟨fun p => by
    have neighbor : Nonempty (Neighbors g x .blue) := ⟨⟨p.val.1, p.property.1⟩⟩
    exact (Nat.card_ne_zero.mpr ⟨neighbor, inferInstance⟩) h⟩
  exact Nat.card_of_isEmpty

end Rainbow.Counting
