import BoxDichotomy.SegmentQueries
import BoxDichotomy.SweepMaintenance

namespace BoxDichotomy
open Finset Sweep
open scoped Classical

/-- Lemma 4.3. A biclique-free incidence graph of horizontal and vertical
segments has at most 27t times the total number of segment occurrences in edges. -/
theorem lemma4_3 {H V : Type*} [Fintype H] [Fintype V]
    (hLo hHi hY : H→ℝ) (vLo vHi vX : V→ℝ) {t : ℕ} (ht : 0<t)
    (free : BipFree (crossing hLo hHi hY vLo vHi vX) t) :
    (∑h,(univ.filter (crossing hLo hHi hY vLo vHi vX h)).card)≤27*t*(Fintype.card H+Fintype.card V) :=
  segment_queries _ _ _ _ _ _ _ free (fun _ initial update=>Sweep.makeCover ht initial update)

end BoxDichotomy
