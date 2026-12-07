import ConvexHoles.AdjacentIndexSectors
import ConvexHoles.LeftOuterAdjacent

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The adjacent instance of the forbidden double run for the actual
indexed wedges in Propositions 21 and 22, with both terminal pairs
included. -/
theorem critical_index_adjacent_doubles {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B : Finset _))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (many : 5≤B.card) (crit : CriticalSplit A B)
    (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B)
    (outer : (outerIn A B).card=2 ∨ (outerIn B A).card=2)
    {c : Space 2} (ca : c∈A) (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    {i : ℕ} (range : i<(forwardRays A c).card)
    (upper : (wedgeOccupants A B c i).card=2) (lower : (wedgeOccupants A B c (i+1)).card=2) :
    (dividedHoles A B).Nonempty := by
  obtain ⟨F⟩ := forward_order (generalPosition_subset gp Finset.subset_union_left) ca
  have clear (a) (aa : a∈A) (ne : a≠c) : a 0≠c 0 := fun eq=>
    ne (xinj (mem_union_left B aa) (mem_union_left B ca) eq)
  let j : Fin (forwardRays A c).card := ⟨i,range⟩
  obtain ⟨u,v,low,high⟩ := F.adjacent_primitives gp ca sep inner clear j
  refine critical_adjacent_doubles gp xinj sep many crit na nb outer ca low.first low.last high.last
    (F.right j) low.positive high.positive low.clean high.clean ?_ ?_
  · simpa only [←low.right] using lower
  · simpa only [←high.right] using upper

end
end ConvexHoles
