import ConvexHoles.CriticalSmallFan
import ConvexHoles.CriticalRightCount
import ConvexHoles.WedgeEighteen

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The critical comparison with two outer right vertices, combining all
possible lengths of the forward fan. -/
theorem critical_right_count (sixFive : FiniteWedgeBound 6 5 false false)
    (sixFour : FiniteWedgeBound 6 4 true true) (fiveFive : FiniteWedgeBound 5 5 true false)
    {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (last : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2)
    (leftSize : 6≤A.card) (rightSize : 6≤B.card) (no : ¬(dividedHoles A B).Nonempty)
    (pairs : NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1)) :
    B.card≤A.card := by
  by_cases short : (forwardRays A c).card≤3
  · exact critical_right_count_short sixFive gp ca sep inj inner crit na two leftSize rightSize no short pairs
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  exact critical_right_count_long sixFive sixFour fiveFive gp ca sep inj inner last crit na two leftSize
    (by omega) no (by omega) (lemma_eighteen_i ca gp L sep no) pairs

end
end ConvexHoles
