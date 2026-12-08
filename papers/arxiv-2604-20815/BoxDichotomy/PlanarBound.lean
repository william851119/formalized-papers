import BoxDichotomy.PlanarSegments
import BoxDichotomy.SegmentBound

namespace BoxDichotomy
open Finset
open scoped Classical

/-- Theorem 3.2. The planar extremal number has order t(m+n).
The upper bound applies to all sizes; the lower comparison applies once
each part has room for t−1 segments. -/
theorem theorem3_2 (n : Fin 2→ℕ) {t : ℕ} (ht : 2≤t) :
    z canonical n t≤27*t*(n 0+n 1) ∧
    ((∀ i,t-1≤n i)→t*(n 0+n 1)≤4*z canonical n t) := by
  refine ⟨z_le (fun B dir free=>?_),planar_lower n t ht⟩
  rw [planar_count B dir]
  have bound := lemma4_3 _ _ _ _ _ _ (by omega : 0<t) (planar_free B dir t free)
  simp only [Fintype.card_fin,Nat.add_comm (n 1) (n 0)] at bound
  unfold planarCross
  convert bound using 1

end BoxDichotomy
