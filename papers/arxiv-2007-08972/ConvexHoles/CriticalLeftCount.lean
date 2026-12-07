import ConvexHoles.CriticalLeftTriples
import ConvexHoles.CriticalSixLeft

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Aichholzer et al., Proposition 21. The two outer left vertices give
an empty sector. Consecutive occupied sectors therefore obey the left
counting bound, including the exceptional six-point configuration. -/
theorem critical_left_count (sixFive : FiniteWedgeBound 6 5 false false)
    (sixFour : FiniteWedgeBound 6 4 true true) {A B : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (crit : CriticalSplit A B) (nb : ¬ConvexPosition B) (two : (outerIn A B).card=2)
    (size : 6≤A.card) (none : ¬(dividedHoles A B).Nonempty) (three : ThreeWindowBound A B c)
    (pairs : NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1)) :
    B.card<A.card := by
  have ia := inj.mono (coe_subset.mpr (Finset.subset_union_left (s₁:=A) (s₂:=B)))
  have ib := inj.mono (coe_subset.mpr (Finset.subset_union_right (s₁:=A) (s₂:=B)))
  have clear (p) (pa : p∈A) (pc : p≠c) : p 0≠c 0 := fun eq=>pc (ia pa ca eq)
  obtain ⟨F⟩ := CriticalSector.two_outer_fan gp ca inner sep ia (by omega) two crit nb
  have eighteen := three_wedge_cap_of_bound three
  by_cases six : A.card=6
  · exact critical_six_left sixFive gp ca sep inj inner crit nb two six none eighteen pairs
      (CriticalSector.fan_six_concentrated sixFive sixFour gp ca sep ib none three six F)
  obtain ⟨count,ends⟩ := two_outer_end gp ca inner sep ia two
  let n := (forwardRays A c).card+1
  let w (k : ℕ) := (wedgeOccupants A B c k).card
  have cap (k) (hk : k<n) : w k≤3 :=
    critical_wedge_occupants gp size sep nb crit ca inner clear (Nat.le_of_lt_succ hk) (Or.inr two.ge) eighteen
  have isolated := CriticalSector.fan_triple_isolation sixFive sixFour gp ca sep ib none three (by omega) F
  have below := proposition_twenty_one_sum w A.card n size count cap pairs isolated (by simpa [n,w] using ends)
  change (∑ k∈range ((forwardRays A c).card+1),(wedgeOccupants A B c k).card)<A.card at below
  rwa [sum_wedge_occupants] at below

end
end ConvexHoles
