import ConvexHoles.HexagonGapQuad
import ConvexHoles.HexagonSides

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

/-- On rays passing through a vacant sector, the two adjacent occupied
sectors cover every outer vertex. The four-sector alternative is eliminated
using the empty quadrilateral between the two actual layer edges. -/
theorem gap_covered {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt}
    {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt} (h : LayeredFan V U B C d)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H) (i : Fin b) {l r x : Pt}
    (prev : fanApex V U B d i=some l) (gap : fanApex V U B d (successor i)=none)
    (next : fanApex V U B d (successor (successor i))=some r)
    (xv : x∈V) (xU : x∉U) (ray : InCone d (B (successor i)) (B (successor (successor i))) x) :
    x∈threeSector (B (successor i)) l (B i) ∨
      x∈threeSector (B (successor (successor (successor i)))) r (B (successor (successor i))) := by
  let j := successor i
  let k := successor j
  have pl := fanApex_spec prev
  have pr := fanApex_spec next
  obtain ⟨dl,al,ul⟩ := h.apex_signs i pl
  obtain ⟨vr,br,dr⟩ := h.apex_signs k pr
  obtain ⟨q,hu,hv,area,support,farU,farV⟩ := h.gap_edge j gap
  let t := successor q
  have coneU : InCone d (C q) (C t) (B j) := hu
  have coneV : InCone d (C q) (C t) (B k) := hv
  have lcore := (mem_filter.mp pl.1).1
  have rcore := (mem_filter.mp pr.1).1
  have outerOut (i : Fin b) (z) (zc : z∈core U) : z≠B i := fun e => (mem_sdiff.mp zc).2 (e ▸ h.outer i)
  have first := h.left_endpoint i q pl coneU
  have second := h.right_endpoint k q pr coneV
  have region : x∉convexHull ℝ (U:Set Pt) := fun inside => xU (h.island.2 x xv inside)
  have side := outside_face (C:=(U:Set Pt)) (mem_filter.mp (h.outer j)).1 (mem_filter.mp (h.outer k)).1
    (subset_convexHull ℝ _ (mem_sdiff.mp h.center_core).1) region (rot (rot (h.outer_pos j h.center_core))) ray
  have lc := orientation_nonzero h.gp (h.island.1 (mem_sdiff.mp lcore).1) (h.outer_mem j) xv
    (outerOut _ _ lcore) (fun e => xU (e ▸ (mem_sdiff.mp lcore).1)) (fun e => xU (e ▸ (mem_filter.mp (h.outer j)).1))
  have rc := orientation_nonzero h.gp (h.outer_mem k) (h.island.1 (mem_sdiff.mp rcore).1) xv
    (outerOut _ _ rcore).symm (fun e => xU (e ▸ (mem_filter.mp (h.outer k)).1)) (fun e => xU (e ▸ (mem_sdiff.mp rcore).1))
  have perm (p q z : Pt) : ({d,p,q}:Set Pt)={q,p,d} := by ext; simp; tauto
  have perm' (p q z : Pt) : ({d,p,q}:Set Pt)={p,q,d} := by ext; simp; tauto
  have cov := vacancy_cover (d:=d) (a:=B i) (u:=B j) (v:=B k) (b:=B (successor k)) (l:=l) (r:=r)
    (by rw [←perm' (B i) (B j) d]; exact pl.2.1)
    (by rw [←perm (B k) (B (successor k)) d]; exact pr.2.1)
    ⟨h.outer_pos i h.center_core,al⟩ ul
    ⟨by turn_from (h.outer_pos k h.center_core),by turn_from br⟩ (by turn_from vr)
    ray side lc rc
  rcases cov with left|middle|right
  · exact Or.inl left
  · exfalso
    obtain ⟨H,size,hole⟩ := vacant_four_sector h.gp h.island (h.outer j) (h.outer k)
      (h.inner_core q) (h.inner_core t) ⟨h.outer_pos j (h.inner_core q),h.outer_pos j (h.inner_core t)⟩
      ⟨farU,farV⟩ support ⟨rot coneU.1,area,rot coneV.2⟩ h.center_mem xv xU ray middle first second
    exact noHex H size hole
  · exact Or.inr right

end
end ConvexHoles.Hexagon
