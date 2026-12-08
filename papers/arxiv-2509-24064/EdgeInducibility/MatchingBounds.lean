import EdgeInducibility.PatternIso
import EdgeInducibility.IteratedBound
import EdgeInducibility.MatchingCoordinates

namespace EdgeInducibility
open SimpleGraph MatchingCoordinates
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {M : G.Subgraph}

/-- Theorem 4.12 on the original graph with its given perfect-matching subgraph. -/
theorem theorem4_12 (perf : M.IsPerfectMatching)
    (unique : ∀w,FractionalPerfect G w→w=matchingWeight M) :
    (localGraph perf).inducibility true ≤
      (2:ℝ)^Fintype.card M.edgeSet*(Fintype.card M.edgeSet).factorial/(aut G:ℝ)*edgeInducibility G ∧
    (2:ℝ)^Fintype.card M.edgeSet*(Fintype.card M.edgeSet).factorial/(aut G:ℝ)*edgeInducibility G ≤
      (localGraph perf).inducibility false := by
  let L := localGraph perf
  have h := L.theorem4_12 (LocalGraph.contract_simple _)
    (L.proposition4_9.mpr ((MatchingCoordinates.proposition4_9 perf).mp unique))
  simpa only [L,aut_iso (graphIso perf),edgeInducibility_iso (graphIso perf)] using h

/-- Theorem 1.5 on the given graph, for at least two matching edges. -/
theorem theorem1_5 (perf : M.IsPerfectMatching)
    (unique : ∀w,FractionalPerfect G w→w=matchingWeight M) (hk : 2≤Fintype.card M.edgeSet) :
    (aut G:ℝ)/((2:ℝ)^Fintype.card M.edgeSet*((Fintype.card M.edgeSet:ℝ)^Fintype.card M.edgeSet-Fintype.card M.edgeSet))
      ≤edgeInducibility G := by
  let L := localGraph perf
  have h := L.theorem1_5 (LocalGraph.contract_simple _)
    (L.proposition4_9.mpr ((MatchingCoordinates.proposition4_9 perf).mp unique)) hk
  simpa only [L,aut_iso (graphIso perf),edgeInducibility_iso (graphIso perf)] using h

end
end EdgeInducibility
