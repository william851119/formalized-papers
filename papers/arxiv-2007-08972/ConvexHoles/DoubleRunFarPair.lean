import ConvexHoles.RunPropagationGeometry

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The five vertices in Figure 10(b) are exposed by five affine
functionals. They are, respectively, the highest ray, the point above
mp, the leftmost point, the point below ms, and the rightmost point. -/
theorem double_run_far_pair_convex {c p t m r s : Space 2}
    (cm : c 0<m 0) (mt : m 0<t 0) (mr : m 0<r 0) (ms : m 0<s 0)
    (tp : t 0<p 0) (ps : p 0<s 0) (rs : r 0<s 0)
    (topT : 0<planarOrientation c t p) (high : 0<planarOrientation c m t)
    (highP : 0<planarOrientation c m p) (lowR : 0<planarOrientation c r m)
    (lowS : 0<planarOrientation c s m) (lowRP : 0<planarOrientation c r p)
    (lowSP : 0<planarOrientation c s p) (above : 0<planarOrientation m p t)
    (below : 0<planarOrientation m r s) : ConvexPosition ({p,t,m,r,s}:Finset _) := by
  let P : Finset (Space 2) := {p,t,m,r,s}
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have mp := mt.trans tp
  have ts := tp.trans ps
  have mpt := straddle_turn cm ms mp lowS highP
  have mst := straddle_turn cm ms mt lowS high
  have mpr := straddle_turn cm mr mp lowR highP
  have signs {a b z : Space 2} (v : 0<planarOrientation a z b) : planarOrientation a b z<0 := by
    rw [orientation_swap a z b];linarith
  have top (a : Space 2) (mem : a∈P) (ne : a≠p) : orientationHeight c p a<orientationHeight c p p := by
    simp only [orientationHeight_apply,orientation_right]
    simp only [P,mem_insert,mem_singleton] at mem
    rcases mem with h|rfl|rfl|rfl|rfl
    exacts [(ne h).elim,signs topT,signs highP,signs lowRP,signs lowSP]
  have aboveLine (a : Space 2) (mem : a∈P) (ne : a≠t) : orientationHeight m p a<orientationHeight m p t := by
    simp only [orientationHeight_apply]
    simp only [P,mem_insert,mem_singleton] at mem
    rcases mem with rfl|h|rfl|rfl|rfl
    exacts [by simpa using above,(ne h).elim,by simpa using above,(signs mpr).trans above,(signs mpt).trans above]
  have left (a : Space 2) (mem : a∈P) (ne : a≠m) : (-L) a<(-L) m := by
    change -a 0< -m 0
    apply neg_lt_neg
    simp only [P,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|h|rfl|rfl
    exacts [mp,mt,(ne h).elim,mr,ms]
  have bot (a : Space 2) (mem : a∈P) (ne : a≠r) :
      (-orientationHeight m s) a<(-orientationHeight m s) r := by
    change -orientationHeight m s a< -orientationHeight m s r
    apply neg_lt_neg
    simp only [orientationHeight_apply]
    have neg := signs below
    simp only [P,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|h|rfl
    exacts [neg.trans mpt,neg.trans mst,by simpa using neg,(ne h).elim,by simpa using neg]
  have right (a : Space 2) (mem : a∈P) (ne : a≠s) : L a<L s := by
    simp only [P,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|h
    exacts [ps,ts,ms,rs,(ne h).elim]
  intro a mem
  change a∈(convexHull ℝ (P:Set (Space 2))).extremePoints ℝ
  have e : a=p ∨ a=t ∨ a=m ∨ a=r ∨ a=s := by simpa only [P,mem_insert,mem_singleton] using (show a∈P from mem)
  rcases e with rfl|rfl|rfl|rfl|rfl
  exacts [vertex_of_strict_max P _ mem top,vertex_of_strict_max P _ mem aboveLine,vertex_of_strict_max P _ mem left,
    vertex_of_strict_max P _ mem bot,vertex_of_strict_max P _ mem right]

end
end ConvexHoles
