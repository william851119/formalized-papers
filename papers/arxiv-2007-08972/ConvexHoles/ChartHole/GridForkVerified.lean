import ConvexHoles.ChartHole.GridChord
import ConvexHoles.ChartHole.ScalePrism

namespace ConvexHoles
open Finset
noncomputable section
variable {d : ℕ} {L R : Finset (Space (d+1))}

theorem SplitData.lowerPrism (D : SplitData d L R) : D.LowerPrism := by
  intro c U V
  exact ChartHole.lower_band_prism D.ranges D.three D.ok D.grid c D.gap_pos.le U V

theorem splitData_glue (D : SplitData d L R) {A B : Finset (Space d)}
    (dis : Disjoint L R) (low : CleanHole (L.image (dropHeight d)) A)
    (high : CleanHole (R.image (dropHeight d)) B) :
    ∃ C : Finset (Space (d+1)), C.card=A.card+B.card ∧ CleanHole (L∪R) C :=
  D.clean_of_lowerPrism D.lowerPrism dis low high

theorem SplitData.chord {k : ℕ} {L R : Finset (Space ((k+1)+1))}
    (D : SplitData (k+1) L R) (b : Bool) {a u v : Space ((k+1)+1)}
    (ha : a ∈ (if b then L else R)) (hu : u ∈ (if b then L else R))
    (hv : v ∈ (if b then R else L)) (s : ℝ) (sp : 0<s) (s1 : s<1)
    (eq : combX (k+1) u=(1-s)*combX (k+1) a+s*combX (k+1) v)
    (ne_ : combX (k+1) a ≠ combX (k+1) v) :
    combZ (k+1) b u < (1-s)*combZ (k+1) b a+s*combZ (k+1) b v :=
  D.chord_of_lowerPrism D.lowerPrism b ha hu hv s sp s1 eq ne_

end
end ConvexHoles
