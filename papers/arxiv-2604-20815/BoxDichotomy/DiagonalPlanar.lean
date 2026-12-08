import BoxDichotomy.DiagonalCount
import BoxDichotomy.SegmentBound

namespace BoxDichotomy.Diagonal.Axes
open Finset Sweep
open scoped Classical
noncomputable section
variable {I H : Type*} [Fintype I] [Nonempty I] [Fintype H] {n : I→ℕ}

theorem slice_bound (A : Axes I H n) {t : ℕ} (ht : 0<t) (free : A.FreeAxes t) (b : Boundary n) :
    (∑h,(univ.filter fun w : Slice b=>A.Inc h w.val).card)≤ 27*t*(Fintype.card H+Fintype.card (Slice b)) := by
  let E := crossing (A.start b) (A.stop b) A.height (fun w : Slice b=>A.bottom w.val) (fun w=>A.topEnd w.val) (fun w=>(level w.val:ℝ))
  have eq (h : H) (w : Slice b) : E h w ↔ A.Inc h w.val := A.crossing_iff b h w
  have no : BipFree E t := by
    rintro ⟨S,T,sc,tc,hit⟩
    exact A.slice_free free b ⟨S,T,sc,tc,fun h hh w hw=>(eq h w).mp (hit h hh w hw)⟩
  have bound := lemma4_3 _ _ _ _ _ _ ht no
  change (∑h,(univ.filter (E h)).card)≤_ at bound
  convert bound using 1
  apply sum_congr rfl
  intro h _
  apply congrArg Finset.card
  ext w
  simp only [mem_filter,mem_univ,true_and,eq]
end
end BoxDichotomy.Diagonal.Axes
