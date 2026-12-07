import ConvexHoles.ValtrBound
import ConvexHoles.ValtrProjection

namespace ConvexHoles

/-- Valtr's lower bound for the largest universally guaranteed hole. -/
theorem valtr_lower_bound {d : ℕ} (hd : 2≤d) : 2*d+1≤guaranteedSize d := by
  obtain ⟨N,h⟩ := large_convex_subset hd (4*d+1)
  exact Valtr.valtr_from_convex_position hd N h

/-- The last lower-bound family in Section 3, using Valtr's theorem in
dimension k−1 and the paper's lifting recurrence in each later dimension. -/
theorem counts_for_extra_vertices {d k : ℕ} (hk : 5≤k) (hdk : k≤d+1) :
    HoleCountLower d (d+k) (d+2-k) 0 :=
  counts_from_valtr hk hdk (valtr_lower_bound (by omega))

end ConvexHoles
