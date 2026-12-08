import EdgeInducibility.CoronaExample
import EdgeInducibility.MatchingBounds

namespace EdgeInducibility
open SimpleGraph MatchingCoordinates
open scoped Classical
noncomputable section

/-- Theorem 1.5 for every matching size at which its displayed denominator is nonzero.
The empty graph contributes one empty copy. -/
theorem theorem1_5_of_ne_one {V : Type*} [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (perf : M.IsPerfectMatching) (unique : ∀w,FractionalPerfect G w→w=matchingWeight M)
    (hk : Fintype.card M.edgeSet≠1) :
    (aut G:ℝ)/((2:ℝ)^Fintype.card M.edgeSet*((Fintype.card M.edgeSet:ℝ)^Fintype.card M.edgeSet-Fintype.card M.edgeSet))
      ≤edgeInducibility G := by
  by_cases zero : Fintype.card M.edgeSet=0
  · letI : IsEmpty M.edgeSet := Fintype.card_eq_zero_iff.mp zero
    have eq : (localGraph perf).matched=corona (⊤ : SimpleGraph M.edgeSet) := by
      ext x
      exact isEmptyElim x.1
    have h := theorem3_2 (⊤ : SimpleGraph M.edgeSet)
    rw [complete_vertexInducibility,←eq,aut_iso (graphIso perf),edgeInducibility_iso (graphIso perf),zero] at h
    have au : (0:ℝ)<aut G := by exact_mod_cast aut_pos G
    norm_num at h
    rw [zero]
    norm_num
    exact le_of_eq (by simpa using (eq_div_iff au.ne').mp h)
  · exact theorem1_5 perf unique (by omega)

end
end EdgeInducibility
