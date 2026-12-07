import ConvexHoles.CriticalFanOrder
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Set

/-- The union of consecutive primitive wedges equals the whole convex angular interval. -/
theorem wedge_split {c u m v : Space 2} (one : 0<planarOrientation c u m)
    (two : 0<planarOrientation c m v) (whole : 0<planarOrientation c u v) :
    planarWedge c u v=planarWedge c u m ∪ planarWedge c m v := by
  have mid := (mem_wedge_iff_sides whole).mpr ⟨one.le,two.le⟩
  apply Set.Subset.antisymm _ (Set.union_subset
    (planarWedge_subset_of_endpoints (wedge_vertices ..).2.1 mid)
    (planarWedge_subset_of_endpoints mid (wedge_vertices ..).2.2))
  intro x hx
  obtain ⟨l,r⟩ := (mem_wedge_iff_sides whole).mp hx
  by_cases left : 0≤planarOrientation c x m
  · exact Or.inl ((mem_wedge_iff_sides one).mpr ⟨l,left⟩)
  · exact Or.inr ((mem_wedge_iff_sides two).mpr ⟨by rw [orientation_swap c x m]; linarith,r⟩)

end ConvexHoles
