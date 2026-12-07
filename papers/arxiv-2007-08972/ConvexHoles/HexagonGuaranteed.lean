import ConvexHoles.HexagonRunBound
import ConvexHoles.HexagonRunPolygon

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Consecutive occupied sectors in an actual minimal shell contain at
most one more outer vertex than there are sectors (Valtr, Lemma 2). -/
theorem minimal_run_bound : MinimalRunEstimate := by
  intro V W gp island order minimal noHex b c _ _ B C d h
  have s := core_eq_extra_of_island island
  have sub : layer W⊆V := (filter_subset ..).trans island.1
  have pos : (layer W).Nonempty := card_pos.mp (by rw [order]; decide)
  apply h.run_bound_from_chain s sub (layer_convex W) pos minimal noHex
  exact h.run_chain_convex s sub (layer_convex W)

/-- Every sufficiently large planar set in general position contains an
empty convex hexagon, with vertices and emptiness in the original set. -/
theorem guaranteed_hexagon : GuaranteedHole 2 6 :=
  six_hole_from_sector_bound minimal_run_bound

/-- The paper's lower bound on the minimum number of holes with d+4
vertices in dimension d. -/
theorem d_plus_four_hole_count {d : ℕ} (hd : 2≤d) : HoleCountLower d (d+4) (d-1) 0 :=
  counts_from_sector_bound minimal_run_bound hd

end
end ConvexHoles.Hexagon
