import ConvexHoles.ReflexCoordinates
import ConvexHoles.SortedWedgeIndices

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

private theorem mul_nonneg_iff_of_neg_left {a b : ℝ} (neg : a<0) : 0≤a*b ↔ b≤0 := by
  exact ⟨fun ab=>le_of_not_gt (fun pos=>(mul_neg_of_neg_of_pos neg pos).not_ge ab),
    mul_nonneg_of_nonpos_of_nonpos neg.le⟩

private theorem mul_nonpos_iff_of_neg_left {a b : ℝ} (neg : a<0) : a*b≤0 ↔ 0≤b := by
  exact ⟨fun ab=>le_of_not_gt (fun nb=>(mul_pos_of_neg_of_neg neg nb).not_ge ab),
    mul_nonpos_of_nonpos_of_nonneg neg.le⟩

private theorem mul_nonpos_iff_of_pos_left {a b : ℝ} (pos : 0<a) : a*b≤0 ↔ b≤0 := by
  exact ⟨fun ab=>le_of_not_gt (fun pb=>(mul_pos pos pb).not_ge ab),
    mul_nonpos_of_nonneg_of_nonpos pos.le⟩

/-- Weak sign characterization of a reflex wedge, including its rays. -/
theorem mem_reflex_iff_sides {c u v p : Space 2} (ori : 0<planarOrientation c u v) :
    p∈reflexWedge c u v ↔ planarOrientation c u p≤0 ∨ planarOrientation c p v≤0 := by
  change (¬∃r s : ℝ,0<r ∧ 0<s ∧ p=c+r • (u-c)+s • (v-c)) ↔ _
  constructor
  · intro neg
    by_contra! yes
    obtain ⟨r,s,hr,hs,eq⟩ := (mem_wedge_iff_sides ori).mpr ⟨yes.1.le,yes.2.le⟩
    subst p
    have a : planarOrientation c u (c+r • (u-c)+s • (v-c))=s*planarOrientation c u v := by
      simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    have b : planarOrientation c (c+r • (u-c)+s • (v-c)) v=r*planarOrientation c u v := by
      simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    exact neg ⟨r,s,(mul_pos_iff_of_pos_right ori).mp (b ▸ yes.2),
      (mul_pos_iff_of_pos_right ori).mp (a ▸ yes.1),rfl⟩
  · rintro side ⟨r,s,hr,hs,rfl⟩
    have a : planarOrientation c u (c+r • (u-c)+s • (v-c))=s*planarOrientation c u v := by
      simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    have b : planarOrientation c (c+r • (u-c)+s • (v-c)) v=r*planarOrientation c u v := by
      simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    exact side.elim (fun le=>(mul_pos hs ori).not_ge (a ▸ le)) (fun le=>(mul_pos hr ori).not_ge (b ▸ le))

/-- The upper angular window starts at a backward ray and stops at a
chosen forward ray. The ascending-slope case is convex. -/
def upperWindow (c u v : Space 2) : Set (Space 2) :=
  if raySlope c u<raySlope c v then planarWedge c v u else reflexWedge c u v

theorem upperWindow_forward {c u v p : Space 2} (ul : u 0<c 0) (vr : c 0<v 0)
    (pr : c 0<p 0) (ne : raySlope c u≠raySlope c v) :
    p∈upperWindow c u v ↔ raySlope c v≤raySlope c p := by
  let s := raySlope c
  have neg := mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr ul)
  have neg' := mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr)
  have pos := mul_pos (sub_pos.mpr vr) (sub_pos.mpr pr)
  have pos' := mul_pos (sub_pos.mpr pr) (sub_pos.mpr vr)
  by_cases uv : s u<s v
  · have ori : 0<planarOrientation c v u :=
      (orientation_eq_slope_difference vr.ne ul.ne.symm).symm ▸ mul_pos_of_neg_of_neg neg (sub_neg.mpr uv)
    rw [upperWindow,if_pos uv,mem_wedge_iff_sides ori,orientation_eq_slope_difference vr.ne pr.ne,
      orientation_eq_slope_difference pr.ne ul.ne.symm,mul_nonneg_iff_of_pos_left pos,
      mul_nonneg_iff_of_neg_left (mul_neg_of_pos_of_neg (sub_pos.mpr pr) (sub_neg.mpr ul)),sub_nonneg,sub_nonpos]
    exact ⟨And.left,fun vp=>⟨vp,uv.le.trans vp⟩⟩
  · have vu := lt_of_le_of_ne (le_of_not_gt uv) ne.symm
    have ori : 0<planarOrientation c u v :=
      (orientation_eq_slope_difference ul.ne.symm vr.ne).symm ▸ mul_pos_of_neg_of_neg neg' (sub_neg.mpr vu)
    rw [upperWindow,if_neg uv,mem_reflex_iff_sides ori,orientation_eq_slope_difference ul.ne.symm pr.ne,
      orientation_eq_slope_difference pr.ne vr.ne,mul_nonpos_iff_of_neg_left
        (mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr pr)),mul_nonpos_iff_of_pos_left pos',sub_nonneg,sub_nonpos]
    exact ⟨fun e=>e.elim (fun up=>vu.le.trans up) id,Or.inr⟩

theorem upperWindow_backward {c u v p : Space 2} (ul : u 0<c 0) (vr : c 0<v 0)
    (pl : p 0<c 0) (ne : raySlope c u≠raySlope c v) :
    p∈upperWindow c u v ↔ raySlope c p≤raySlope c u := by
  let s := raySlope c
  have neg := mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr ul)
  have neg' := mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr)
  have pos := mul_pos_of_neg_of_neg (sub_neg.mpr pl) (sub_neg.mpr ul)
  have pos' := mul_pos_of_neg_of_neg (sub_neg.mpr ul) (sub_neg.mpr pl)
  by_cases uv : s u<s v
  · have ori : 0<planarOrientation c v u :=
      (orientation_eq_slope_difference vr.ne ul.ne.symm).symm ▸ mul_pos_of_neg_of_neg neg (sub_neg.mpr uv)
    rw [upperWindow,if_pos uv,mem_wedge_iff_sides ori,orientation_eq_slope_difference vr.ne pl.ne.symm,
      orientation_eq_slope_difference pl.ne.symm ul.ne.symm,mul_nonneg_iff_of_neg_left
        (mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr pl)),mul_nonneg_iff_of_pos_left pos,sub_nonpos,sub_nonneg]
    exact ⟨And.right,fun pu=>⟨pu.trans uv.le,pu⟩⟩
  · have vu := lt_of_le_of_ne (le_of_not_gt uv) ne.symm
    have ori : 0<planarOrientation c u v :=
      (orientation_eq_slope_difference ul.ne.symm vr.ne).symm ▸ mul_pos_of_neg_of_neg neg' (sub_neg.mpr vu)
    rw [upperWindow,if_neg uv,mem_reflex_iff_sides ori,orientation_eq_slope_difference ul.ne.symm pl.ne.symm,
      orientation_eq_slope_difference pl.ne.symm vr.ne,mul_nonpos_iff_of_pos_left pos',
      mul_nonpos_iff_of_neg_left (mul_neg_of_neg_of_pos (sub_neg.mpr pl) (sub_pos.mpr vr)),sub_nonpos,sub_nonneg]
    exact ⟨fun e=>e.elim id (fun pv=>pv.trans vu.le),Or.inl⟩

end
end ConvexHoles
