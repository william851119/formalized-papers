import ConvexHoles.FlankChords
import ConvexHoles.WedgeOrder
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

private theorem split_window {c u m v x : Space 2} (one : 0<planarOrientation c u m)
    (two : 0<planarOrientation c m v) (whole : 0<planarOrientation c u v)
    (hit : x∈planarWedge c u v) : x∈planarWedge c u m ∨ x∈planarWedge c m v := by
  obtain ⟨l,r⟩ := (mem_wedge_iff_sides whole).mp hit
  by_cases side : 0≤planarOrientation c x m
  · exact Or.inl ((mem_wedge_iff_sides one).mpr ⟨l,side⟩)
  · exact Or.inr ((mem_wedge_iff_sides two).mpr ⟨by rw [orientation_swap c x m]; linarith,r⟩)

private theorem strict_flank_sides {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) {c u v z : Space 2}
    (ca : c∈A) (ua : u∈A) (va : v∈A) (zb : z∈B)
    (ori : 0<planarOrientation c u v) (w : z∈planarWedge c u v) :
    0<planarOrientation c u z ∧ 0<planarOrientation c z v := by
  obtain ⟨l,r⟩ := (mem_wedge_iff_sides ori).mp w
  have separate {a : Space 2} (aa : a∈A) : a≠z := fun e=>(sep a aa z zb).ne (congrArg (fun x : Space 2=>x 0) e)
  have cu : c≠u := by rintro rfl; simp [planarOrientation] at ori
  have cv : c≠v := by rintro rfl; simp at ori
  exact ⟨l.lt_of_ne (orientation_nonzero gp (mem_union_left _ ca) (mem_union_left _ ua) (mem_union_right _ zb)
    cu (separate ca) (separate ua)).symm,r.lt_of_ne (orientation_nonzero gp (mem_union_left _ ca)
    (mem_union_right _ zb) (mem_union_left _ va) (separate ca) cv (separate va).symm).symm⟩

/-- Claim 12.1, Figure 8(a). A right point in the upper flanking
primitive wedge lies beyond the chord of the middle wedge. -/
theorem upper_flank_convex_chord {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    {c u m v z : Space 2} (ca : c∈A) (ua : u∈A) (ma : m∈A) (va : v∈A) (zb : z∈B)
    (extreme : m∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (one : 0<planarOrientation c u m) (two : 0<planarOrientation c m v) (whole : 0<planarOrientation c u v)
    (clean₁ : ∀x∈A,x∈planarWedge c u m → x=c ∨ x=u ∨ x=m)
    (clean₂ : ∀x∈A,x∈planarWedge c m v → x=c ∨ x=m ∨ x=v)
    (hit : z∈planarWedge c m v) : planarOrientation u m z<0 := by
  have cumv := outer_middle_turn ca ua ma va extreme one two whole
  have mid := (mem_wedge_iff_sides whole).mpr ⟨one.le,two.le⟩
  have sub := planarWedge_subset_of_endpoints mid (wedge_vertices c u v).2.2
  have chord := wedge_beyond_chord two hit (sep _ ca _ zb) (sep _ ma _ zb) (sep _ va _ zb)
  have sides := strict_flank_sides gp sep ca ma va zb two hit
  apply protected_chord gp sep no va ca ua ma zb
    (by rwa [orientation_cyclic v c u]) (by rwa [orientation_cyclic v c m])
    (by rwa [orientation_cyclic v u m]) one (convex_planarWedge c u v)
    (wedge_vertices ..).2.2 (wedge_vertices ..).1 (wedge_vertices ..).2.1 mid (sub hit) _
    (by rw [orientation_cyclic v c z]; exact sides.2) (by rw [orientation_cyclic v m z]; exact chord)
  intro x xa xw
  rcases split_window one two whole xw with a|b
  · have := clean₁ x xa a
    tauto
  · have := clean₂ x xa b
    tauto

/-- Claim 12.1, Figure 8(b). At the terminal reflex pair the three
highest forward left rays form the empty quadrilateral on the other side.
Intersecting the outward half-plane with x ≥ x(c) excludes all backward
left vertices, including possible blockers of the trial pentagon. -/
theorem upper_flank_terminal_chord {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    {c r u m z : Space 2} (ca : c∈A) (ra : r∈A) (ua : u∈A) (ma : m∈A) (zb : z∈B)
    (extreme : u∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (rr : c 0<r 0) (mr : c 0<m 0)
    (highest : ∀a∈A,c 0<a 0 → raySlope c a≤raySlope c m)
    (one : 0<planarOrientation c r u) (two : 0<planarOrientation c u m) (whole : 0<planarOrientation c r m)
    (clean₁ : ∀x∈A,x∈planarWedge c r u → x=c ∨ x=r ∨ x=u)
    (clean₂ : ∀x∈A,x∈planarWedge c u m → x=c ∨ x=u ∨ x=m)
    (above : 0<planarOrientation c m z) (ur : c 0<u 0) : planarOrientation u m z<0 := by
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  let W : Set (Space 2) := (L ⁻¹' Ici (c 0)) ∩ (orientationHeight c r ⁻¹' Ici 0)
  have test (x : Space 2) : x∈W ↔ c 0≤x 0 ∧ 0≤planarOrientation c r x := by simp [W,L]
  have convex : Convex ℝ W := ((convex_Ici _).linear_preimage L).inter ((convex_Ici _).affine_preimage _)
  have zr := sep c ca z zb
  have rz : 0<planarOrientation c r z := (orientation_pos_iff_slope_lt rr zr).mpr
    (((orientation_pos_iff_slope_lt rr mr).mp whole).trans ((orientation_pos_iff_slope_lt mr zr).mp above))
  apply protected_chord gp sep no ca ra ua ma zb one whole two
    (outer_middle_turn ca ra ua ma extreme one two whole) convex
    ((test _).mpr ⟨le_rfl,by simp⟩) ((test _).mpr ⟨rr.le,by simp⟩)
    ((test _).mpr ⟨ur.le,one.le⟩) ((test _).mpr ⟨mr.le,whole.le⟩)
    ((test _).mpr ⟨zr.le,rz.le⟩) _ rz above
  intro x xa xw
  by_cases xc : x=c
  · exact Or.inl xc
  obtain ⟨xr,left⟩ := (test _).mp xw
  have xf := xr.lt_of_ne (clear x xa xc).symm
  have right : 0≤planarOrientation c x m := by
    rw [orientation_eq_slope_difference xf.ne mr.ne]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr xf.le) (sub_nonneg.mpr mr.le)) (sub_nonneg.mpr (highest _ xa xf))
  have cover := (mem_wedge_iff_sides whole).mpr ⟨left,right⟩
  rcases split_window one two whole cover with a|b
  · have := clean₁ x xa a
    tauto
  · have := clean₂ x xa b
    tauto

end
end ConvexHoles
