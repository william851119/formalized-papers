import ConvexHoles.HexagonFanData

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The two cyclic layer lists and the center of the triangles in the
four-layer reduction. U starts at the second layer of the original shell. -/
structure LayeredFan {b c : ℕ} [NeZero b] [NeZero c] (V U : Finset Pt)
    (B : Fin b ↪ Pt) (C : Fin c ↪ Pt) (d : Pt) : Prop where
  gp : GeneralPosition V
  island : IsIsland V U
  bs : 3≤b
  cs : 2≤c
  bi : univ.image B=layer U
  ci : univ.image C=layer (core U)
  bt : PositiveTurns B
  ct : PositiveTurns C
  dc : d∈core (core U)

namespace LayeredFan
variable {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt} {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt}
variable (h : LayeredFan V U B C d)
include h

theorem outer (t : Fin b) : B t∈layer U := h.bi ▸ mem_image_of_mem B (mem_univ t)
theorem inner (t : Fin c) : C t∈layer (core U) := h.ci ▸ mem_image_of_mem C (mem_univ t)
theorem inner_core (t : Fin c) : C t∈core U := (mem_filter.mp (h.inner t)).1
theorem outer_mem (t : Fin b) : B t∈V := h.island.1 (mem_filter.mp (h.outer t)).1
theorem inner_mem (t : Fin c) : C t∈V := h.island.1 (mem_sdiff.mp (h.inner_core t)).1
theorem center_core : d∈core U := (mem_sdiff.mp h.dc).1
theorem center_mem : d∈V := h.island.1 (mem_sdiff.mp h.center_core).1
theorem center_ne_outer (t : Fin b) : d≠B t := fun eq => (mem_sdiff.mp h.center_core).2 (eq ▸ h.outer t)
theorem center_ne_inner (t : Fin c) : d≠C t := fun eq => (mem_sdiff.mp h.dc).2 (eq ▸ h.inner t)
theorem outer_ne_inner (t : Fin b) (k : Fin c) : B t≠C k := fun eq => (mem_sdiff.mp (h.inner_core k)).2 (eq ▸ h.outer t)
theorem center_hull : d∈convexHull ℝ ((layer (core U)):Set Pt) := by rw [layer_hull]; exact subset_convexHull ℝ _ h.center_core
theorem inner_hull_eq : convexHull ℝ (Set.range C)=convexHull ℝ (↑(core U):Set Pt) := by
  have eq : Set.range C=(layer (core U):Set Pt) := by ext x; simp [←h.ci]
  rw [eq,layer_hull]
theorem outer_hull_eq : convexHull ℝ (Set.range B)=convexHull ℝ (U:Set Pt) := by
  have eq : Set.range B=(layer U:Set Pt) := by ext x; simp [←h.bi]
  rw [eq,layer_hull]

theorem outer_pos (i) {x} (inc : x∈core U) : 0<planarOrientation (B i) (B (successor i)) x := by
  have two : 2≤b := le_trans (by decide : 2≤3) h.bs
  apply lt_of_le_of_ne (edge_side two h.bt i (h.outer_hull_eq ▸ subset_convexHull ℝ _ (mem_sdiff.mp inc).1))
  exact (orientation_nonzero h.gp (h.outer_mem i) (h.outer_mem _) (h.island.1 (mem_sdiff.mp inc).1)
    (B.injective.ne (successor_ne two i).symm)
    (fun eq => (mem_sdiff.mp inc).2 (eq ▸ h.outer _)) (fun eq => (mem_sdiff.mp inc).2 (eq ▸ h.outer _))).symm

theorem apex_signs (i : Fin b) {w : Pt} (spec : IsFanApex V U B d i w) :
    0<planarOrientation d (B i) w ∧ 0<planarOrientation (B i) (B (successor i)) w ∧
      0<planarOrientation (B (successor i)) d w := by
  have wU := (mem_filter.mp spec.1).1
  have wv := h.island.1 (mem_sdiff.mp wU).1
  have nw : d≠w := fun e => (mem_sdiff.mp h.dc).2 (e ▸ spec.1)
  have bw (t) : B t≠w := fun e => (mem_sdiff.mp wU).2 (e ▸ h.outer t)
  have pos := h.outer_pos i h.center_core
  have tri := (mem_triangle_iff_sides ((orientation_cyclic d (B i) (B (successor i))).symm ▸ pos)).mp spec.2.1
  exact ⟨lt_of_le_of_ne tri.1 (orientation_nonzero h.gp h.center_mem (h.outer_mem i) wv (h.center_ne_outer _) nw (bw _)).symm,
    h.outer_pos i wU,lt_of_le_of_ne tri.2.2 (orientation_nonzero h.gp (h.outer_mem _) h.center_mem wv
      (h.center_ne_outer _).symm (bw _) nw).symm⟩

/-- The inner edge seen from a vacant outer triangle, with its supporting
line and both strict outside inequalities. -/
theorem gap_edge (i : Fin b) (vacant : fanApex V U B d i=none) :
    ∃j : Fin c, let p:=C j; let q:=C (successor j)
      InCone d p q (B i) ∧ InCone d p q (B (successor i)) ∧ 0<planarOrientation p q d ∧
      (∀z∈core U,0≤planarOrientation p q z) ∧
      planarOrientation p q (B i)<0 ∧ planarOrientation p q (B (successor i))<0 := by
  have dh : d∈convexHull ℝ (Set.range C) := h.inner_hull_eq ▸ subset_convexHull ℝ _ h.center_core
  obtain ⟨j,first⟩ := fan_ray h.gp h.inner_mem h.center_mem (h.outer_mem i) (h.center_ne_outer i)
    h.center_ne_inner (h.outer_ne_inner i) dh
  have back (z) (zc : z∈core U) := edge_side h.cs h.ct j (h.inner_hull_eq ▸ subset_convexHull ℝ _ zc)
  have pos : 0<planarOrientation (C j) (C (successor j)) d := lt_of_le_of_ne (back d h.center_core)
    (orientation_nonzero h.gp (h.inner_mem j) (h.inner_mem _) h.center_mem (C.injective.ne (successor_ne h.cs j).symm)
      (h.center_ne_inner _).symm (h.center_ne_inner _).symm).symm
  have angle := (orientation_cyclic d (C j) (C (successor j))).symm ▸ pos
  have vu := (orientation_cyclic d (B i) (B (successor i))).symm ▸ h.outer_pos i h.center_core
  have no (k : Fin c) : ¬InCone d (B i) (B (successor i)) (C k) := by
    intro inc
    have inside := (mem_triangle_iff_sides vu).mpr ⟨inc.1.le,(h.outer_pos i (h.inner_core k)).le,
      (orientation_cyclic (B (successor i)) d (C k)).symm ▸ inc.2.le⟩
    have hit := (fanApex_occupied h.gp h.island h.bi h.bt (le_trans (by decide : 2≤3) h.bs) h.dc i).mpr ⟨C k,h.inner k,inside⟩
    simp [vacant] at hit
  have second := cone_propagates angle first vu (orientation_nonzero h.gp h.center_mem (h.inner_mem _) (h.outer_mem _)
    (h.center_ne_inner _) (h.center_ne_outer _) (h.outer_ne_inner _ _).symm) (no _)
  have beyond (t : Fin b) (ray : InCone d (C j) (C (successor j)) (B t)) : planarOrientation (C j) (C (successor j)) (B t)<0 := by
    apply outside_face (C:=Set.range C) (Set.mem_range_self _) (Set.mem_range_self _) dh _ angle ray
    intro inside
    have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (show core U⊆U from sdiff_subset))
    have ex := inter_extremePoints_subset_extremePoints_of_subset hull ⟨h.inner_hull_eq ▸ inside,(mem_filter.mp (h.outer t)).2⟩
    exact (mem_sdiff.mp (extremePoints_convexHull_subset ex)).2 (h.outer t)
  exact ⟨j,first,second,pos,back,beyond _ first,beyond _ second⟩

end LayeredFan
end
end ConvexHoles.Hexagon
