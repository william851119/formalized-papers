import ConvexHoles.DoubleRunOrientation
import ConvexHoles.CriticalAdjacentIndex

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The source run exclusion for the critical configurations in
Propositions 21 and 22, using the certified first comparison in the
two orientations of the fan. -/
theorem critical_no_double_run_of_first_sides {A B : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (rightmost : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B)
    (outer : (outerIn A B).card=2 ∨ (outerIn B A).card=2) (six : 6≤B.card)
    (no : ¬(dividedHoles A B).Nonempty)
    (seed : 3≤(forwardRays A c).card → FirstDoubleSide A B c ∧
      FirstDoubleSide (A.image flipHeight) (B.image flipHeight) (flipHeight c)) :
    NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1) := by
  intro i j ij endpt first last single
  by_cases short : j=i+1
  · apply no
    exact critical_index_adjacent_doubles gp xinj sep (by omega) crit na nb outer ca inner (by omega) first (short ▸ last)
  have gap : i+1<j := by omega
  have fit : j≤(forwardRays A c).card := by omega
  have three := three_rays_in_double_run (k:=i+1) (by omega) gap fit six first (single _ (by omega) gap) last
  obtain ⟨forward,reverse⟩ := seed three
  exact nonadjacent_double_run gp sep no xinj ca inner (fun a aa ar=>not_not.mp (fun non=>(rightmost a aa non).not_gt ar))
    six forward reverse gap fit first last single

end
end ConvexHoles
