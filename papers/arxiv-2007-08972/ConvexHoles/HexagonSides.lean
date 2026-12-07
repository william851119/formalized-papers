import ConvexHoles.HexagonNeighborEdge
import ConvexHoles.HexagonLayersData

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

private theorem rot {a b c : Pt} (h : 0<planarOrientation a b c) : 0<planarOrientation b c a :=
  orientation_cyclic a b c ▸ h

private theorem rev {a b c : Pt} (h : 0<planarOrientation a b c) : planarOrientation b a c<0 := by
  rw [orientation_cyclic,orientation_swap]; exact neg_neg_of_pos h

local macro "turn_from " h:term : tactic =>
  `(tactic| first | exact $h | exact rot $h | exact rot (rot $h) | exact rev $h | exact rev (rot $h) | exact rev (rot (rot $h)))

namespace LayeredFan
variable {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt} {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt}
variable (h : LayeredFan V U B C d)
include h

theorem edge_data (q : Fin c) : 0<planarOrientation (C q) (C (successor q)) d ∧
    ∀z∈core U,0≤planarOrientation (C q) (C (successor q)) z := by
  have back (z) (zc : z∈core U) := edge_side h.cs h.ct q (h.inner_hull_eq ▸ subset_convexHull ℝ _ zc)
  exact ⟨lt_of_le_of_ne (back d h.center_core) (orientation_nonzero h.gp (h.inner_mem q) (h.inner_mem _) h.center_mem
    (C.injective.ne (successor_ne h.cs q).symm) (h.center_ne_inner _).symm (h.center_ne_inner _).symm).symm,back⟩

/-- Left endpoint of an inner edge straddling the ray through an outer vertex. -/
theorem left_endpoint (i : Fin b) (q : Fin c) {l : Pt} (pl : IsFanApex V U B d i l)
    (coneU : InCone d (C q) (C (successor q)) (B (successor i))) :
    C q∈convexHull ℝ ({d,l,B (successor i)}:Set Pt) := by
  let j := successor i
  let t := successor q
  obtain ⟨dl,al,ul⟩ := h.apex_signs i pl
  obtain ⟨area,support⟩ := h.edge_data q
  have lcore := (mem_filter.mp pl.1).1
  have outerOut (i : Fin b) (z) (zc : z∈core U) : z≠B i := fun e => (mem_sdiff.mp zc).2 (e ▸ h.outer i)
  exact endpoint_of_empty_apex (s:=1) (Or.inl rfl) h.gp (layer_convex (core U))
    (d:=d) (a:=B i) (u:=B j) (l:=l) (c:=C q) (e:=C t) pl.1 (h.inner q) (h.inner t) (h.inner_mem q) h.center_hull
    (fun eq => (mem_sdiff.mp h.dc).2 (eq ▸ pl.1)) (outerOut i _ (h.inner_core q)) (outerOut j _ (h.inner_core q))
    pl.2.2 (by simp only [sArea,one_mul]; turn_from area) (by simpa [sArea] using support l lcore)
    (by simpa [sArea] using coneU.1) (by simpa [sArea] using coneU.2)
    (by simp only [sArea,one_mul]; turn_from ul) (by simpa [sArea] using (h.outer_pos i (h.inner_core q)).le)
    (by simp only [sArea,one_mul]; turn_from dl) (by simp only [sArea,one_mul]; turn_from al)

/-- Right endpoint of the straddling inner edge, using the other outer fan triangle. -/
theorem right_endpoint (k : Fin b) (q : Fin c) {r : Pt} (pr : IsFanApex V U B d k r)
    (coneV : InCone d (C q) (C (successor q)) (B k)) :
    C (successor q)∈convexHull ℝ ({d,r,B k}:Set Pt) := by
  let t := successor q
  obtain ⟨vr,br,dr⟩ := h.apex_signs k pr
  obtain ⟨area,support⟩ := h.edge_data q
  have rcore := (mem_filter.mp pr.1).1
  have outerOut (i : Fin b) (z) (zc : z∈core U) : z≠B i := fun e => (mem_sdiff.mp zc).2 (e ▸ h.outer i)
  have flip (a b z : Pt) : planarOrientation b a z= -planarOrientation a b z := by unfold planarOrientation; ring
  exact endpoint_of_empty_apex (s:= -1) (Or.inr rfl) h.gp (layer_convex (core U))
    (d:=d) (a:=B (successor k)) (u:=B k) (l:=r) (c:=C t) (e:=C q) pr.1 (h.inner t) (h.inner q) (h.inner_mem t) h.center_hull
    (fun eq => (mem_sdiff.mp h.dc).2 (eq ▸ pr.1)) (outerOut _ _ (h.inner_core t)) (outerOut _ _ (h.inner_core t))
    (by rw [Finset.insert_comm (B (successor k)) (B k)]; exact pr.2.2)
    (by simp only [sArea,neg_one_mul,neg_pos]; turn_from area)
    (by simpa [sArea,flip (C q) (C t) r] using support r rcore)
    (by simp only [sArea,neg_one_mul,neg_pos]; turn_from coneV.2) (by simp only [sArea,neg_one_mul,neg_pos]; turn_from coneV.1)
    (by simp only [sArea,neg_one_mul,neg_pos]; turn_from vr)
    (by simpa [sArea,flip (B k) (B (successor k)) (C t)] using (h.outer_pos k (h.inner_core t)).le)
    (by simp only [sArea,neg_one_mul,neg_pos]; turn_from dr) (by simp only [sArea,neg_one_mul,neg_pos]; turn_from br)

end LayeredFan
end
end ConvexHoles.Hexagon
