import RedBlue.HortonTriangleUpper
import RedBlue.HortonExistence
import RedBlue.Minimum

namespace RedBlue
open Finset ConvexHoles HortonUpper
open scoped Classical
noncomputable section

private theorem mixed_subset_all (R B : Finset Point) :
    triangles R B Set.univ ⊆ allTriangles (R ∪ B) := by
  intro A h
  obtain ⟨shape, _, _, _, clean⟩ := mem_triangles.mp h
  exact mem_filter.mpr ⟨mem_powersetCard.mpr shape, clean⟩

/-- A balanced coloring of a sparse Horton set witnesses both upper bounds in
the introduction and a quadratic upper bound on the minimum combined mixed count. -/
theorem sparse_balanced_coloring (n : ℕ) :
    ∃ R B : Finset Point, R.card = n ∧ B.card = n ∧ Disjoint R B ∧ GeneralPosition (R ∪ B) ∧
      (monochromatic R B).card ≤ 8*n^2 ∧ (triangles R B Set.univ).card ≤ 8*n^2 ∧
      (triangles R B Set.univ).card + (triangles B R Set.univ).card ≤ 8*n^2 := by
  obtain ⟨H, hort, gp⟩ := exists_planar_horton (2*n)
  let S := univ.image H
  have ordered : StrictMono (fun i => H i 0) := by cases hort <;> assumption
  have inj : Function.Injective H := fun _ _ h => ordered.injective (congrArg (fun p : Point => p 0) h)
  have size : S.card = 2*n := by simp [S, card_image_of_injective _ inj]
  obtain ⟨R, sub, red⟩ := exists_subset_card_eq (s := S) (n := n) (by omega)
  let B := S \ R
  have cover : R ∪ B = S := union_sdiff_of_subset sub
  have blue : B.card = n := by dsimp only [B]; rw [card_sdiff_of_subset sub, size, red]; omega
  have dis : Disjoint R B := Finset.disjoint_left.mpr fun _ r b => (mem_sdiff.mp b).2 r
  have bound : (allTriangles (R ∪ B)).card ≤ 8*n^2 := by
    rw [cover]
    exact (allTriangles_bound hort).trans_eq (by ring)
  have mono : monochromatic R B ⊆ allTriangles (R ∪ B) := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
  have left := mixed_subset_all R B
  have right : triangles B R Set.univ ⊆ allTriangles (R ∪ B) := by
    simpa only [union_comm B R] using mixed_subset_all B R
  have separate : Disjoint (triangles R B Set.univ) (triangles B R Set.univ) := by
    apply Finset.disjoint_left.mpr
    intro A h k
    have r := (mem_triangles.mp h).2.2.1
    have b := (mem_triangles.mp k).2.2.2.1
    omega
  refine ⟨R, B, red, blue, dis, cover ▸ gp, (card_le_card mono).trans bound,
    (card_le_card left).trans bound, ?_⟩
  rw [← card_union_of_disjoint separate]
  exact (card_le_card (union_subset left right)).trans bound

/-- The two extremal functions in Questions 1 and 2 are both O(n²). -/
theorem minimum_quadratic_upper (n : ℕ) :
    leastMonochromatic n ≤ 8*n^2 ∧ leastRedRedBlue n ≤ 8*n^2 := by
  obtain ⟨R, B, red, blue, dis, gp, mono, mixed, _⟩ := sparse_balanced_coloring n
  exact ⟨(balancedMinimum_le (count := fun U V => (monochromatic U V).card) red blue dis gp).trans mono,
    (balancedMinimum_le (count := fun U V => (triangles U V Set.univ).card) red blue dis gp).trans mixed⟩

end
end RedBlue
