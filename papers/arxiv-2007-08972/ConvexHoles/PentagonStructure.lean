import ConvexHoles.CriticalEndgame
import ConvexHoles.CriticalLeftCount
import ConvexHoles.PropositionTwentyTwo
import ConvexHoles.SourceDoubleRun

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The large critical case of the divided-pentagon theorem. The three
finite wedge bounds enter the two color counts at their stated sizes. -/
theorem large_critical_divided (sixFive : FiniteWedgeBound 6 5 false false)
    (sixFour : FiniteWedgeBound 6 4 true true) (fiveFive : FiniteWedgeBound 5 5 true false) :
    LargeCriticalDivided := by
  apply large_critical_of_comparisons
  intro A B gp sep inj ha hb na nb crit no
  obtain ⟨c,ca,inner,last⟩ := rightmost_inner na
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have pairs := critical_no_double_run gp sep inj ca inner last crit na nb
  constructor
  · intro two
    exact critical_left_count sixFive sixFour gp ca sep inj inner crit nb two ha no
      (lemma_eighteen_i ca gp L sep no) (pairs (Or.inl two) hb no)
  · intro two
    exact critical_right_count sixFive sixFour fiveFive gp ca sep inj inner last crit na two
      ha hb no (pairs (Or.inr two) hb no)

end
end ConvexHoles
