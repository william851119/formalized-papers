import Rainbow.TriangleCount
import Mathlib.Data.Set.Finite.Lattice

/-! Isolated vertices can be removed even when the original vertex type is infinite. -/

namespace Rainbow.Counting

universe u
variable {V : Type u}

private def colorSupport (g : Graph V) (c : Color) : Set V :=
  ⋃ e : Edges g c, (e.val : Set V)

/-- The vertices incident with at least one colored edge. -/
def vertexSupport (g : Graph V) : Set V :=
  colorSupport g .red ∪ colorSupport g .green ∪ colorSupport g .blue

private theorem inSupport {g : Graph V} {x y : V} {c : Color} (h : g.color x y = some c) :
    x ∈ vertexSupport g := by
  let e : Edges g c := ⟨endpoints x y, x, y, rfl, h⟩
  have hm : x ∈ colorSupport g c := Set.mem_iUnion_of_mem e (Or.inl rfl : endpoints x y x)
  cases c with
  | red => exact Or.inl (Or.inl hm)
  | green => exact Or.inl (Or.inr hm)
  | blue => exact Or.inr hm

private theorem finite_colorSupport (g : Graph V) (c : Color) [Finite (Edges g c)] :
    (colorSupport g c).Finite := by
  apply Set.finite_iUnion
  rintro ⟨e, a, b, rfl, _⟩
  exact Set.Finite.insert a (Set.finite_singleton b)

theorem finite_vertexSupport (g : Graph V)
    [Finite (Edges g .red)] [Finite (Edges g .green)] [Finite (Edges g .blue)] :
    (vertexSupport g).Finite :=
  ((finite_colorSupport g .red).union (finite_colorSupport g .green)).union (finite_colorSupport g .blue)

/-- The induced graph on incident vertices, with the original color of every edge. -/
def supportGraph (g : Graph V) : Graph (vertexSupport g) where
  color x y := g.color x.val y.val
  symm x y := g.symm x.val y.val
  loopless x := g.loopless x.val

private theorem image_endpoints {g : Graph V} (a b : vertexSupport g) :
    Subtype.val '' (endpoints a b : Set (vertexSupport g)) = endpoints a.val b.val := by
  ext x
  change (∃ t : vertexSupport g, (t = a ∨ t = b) ∧ t.val = x) ↔ x = a.val ∨ x = b.val
  constructor
  · rintro ⟨t, h | h, rfl⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

private def embedEdge (g : Graph V) (c : Color) (e : Edges (supportGraph g) c) : Edges g c :=
  ⟨Subtype.val '' (e.val : Set (vertexSupport g)), by
    obtain ⟨a, b, he, hc⟩ := e.property
    exact ⟨a.val, b.val, (congrArg (Set.image Subtype.val) he).trans (image_endpoints a b), hc⟩⟩

noncomputable def supportEdgeEquiv (g : Graph V) (c : Color) : Edges (supportGraph g) c ≃ Edges g c :=
  Equiv.ofBijective (embedEdge g c) ⟨by
    intro e f h
    exact Subtype.ext ((Set.image_injective.mpr Subtype.val_injective) (congrArg Subtype.val h)), by
    rintro ⟨e, x, y, rfl, h⟩
    let a : vertexSupport g := ⟨x, inSupport h⟩
    let b : vertexSupport g := ⟨y, inSupport ((g.symm y x).trans h)⟩
    exact ⟨⟨endpoints a b, a, b, rfl, h⟩, Subtype.ext (image_endpoints a b)⟩⟩

private def supportRootedEquiv (g : Graph V) :
    ((x : vertexSupport g) × Rooted (supportGraph g) x) ≃ ((x : V) × Rooted g x) where
  toFun t := ⟨t.1.val, ⟨(t.2.val.1.val, t.2.val.2.val), t.2.property⟩⟩
  invFun t := by
    obtain ⟨x, ⟨⟨y, z⟩, h⟩⟩ := t
    let a : vertexSupport g := ⟨x, inSupport h.1⟩
    let b : vertexSupport g := ⟨y, inSupport h.2.1⟩
    let c : vertexSupport g := ⟨z, inSupport ((g.symm z x).trans h.2.2)⟩
    exact ⟨a, ⟨(b, c), h⟩⟩
  left_inv := by rintro ⟨a, ⟨⟨b, c⟩, h⟩⟩; rfl
  right_inv := by rintro ⟨a, ⟨⟨b, c⟩, h⟩⟩; rfl

noncomputable def supportTriangleEquiv (g : Graph V) :
    UnorderedTriangles (supportGraph g) ≃ UnorderedTriangles g :=
  ((rootedTriangleEquiv (supportGraph g)).symm.trans (supportRootedEquiv g)).trans (rootedTriangleEquiv g)

/-- Finite color classes imply an actual finite set of unordered rainbow triangles. -/
theorem finite_unorderedTriangles (g : Graph V)
    [Finite (Edges g .red)] [Finite (Edges g .green)] [Finite (Edges g .blue)] :
    Finite (UnorderedTriangles g) := by
  classical
  letI : Fintype (vertexSupport g) := (finite_vertexSupport g).fintype
  let e := (supportTriangleEquiv g).symm.trans (rootedTriangleEquiv (supportGraph g)).symm
  exact Finite.of_injective e e.injective

/-- Transfer a bound proved on finite vertex types to every graph with finite
color classes, including graphs with infinitely many isolated vertices. -/
theorem bound_of_finite_color_classes
    (finiteBound : ∀ (W : Type u) [Fintype W] (h : Graph W),
      Nat.card (UnorderedTriangles h) ^ 2 ≤
        2 * Nat.card (Edges h .red) * Nat.card (Edges h .green) * Nat.card (Edges h .blue))
    (g : Graph V) [Finite (Edges g .red)] [Finite (Edges g .green)] [Finite (Edges g .blue)] :
    Nat.card (UnorderedTriangles g) ^ 2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) := by
  letI := (finite_vertexSupport g).fintype
  have h := finiteBound (vertexSupport g) (supportGraph g)
  simpa only [Nat.card_congr (supportTriangleEquiv g), Nat.card_congr (supportEdgeEquiv g .red),
    Nat.card_congr (supportEdgeEquiv g .green), Nat.card_congr (supportEdgeEquiv g .blue)] using h

end Rainbow.Counting
