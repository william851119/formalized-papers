import ConvexHoles.HexagonExtremeCap

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Valtr's fan apex can be chosen on the immediately following convex
layer. The resulting triangle is empty of every point of the original set. -/
theorem layer_apex {V U : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V U)
    {u v d : Pt} (ub : u∈layer U) (vb : v∈layer U) (dc : d∈core (core U))
    (area : 0<planarOrientation u v d)
    (side : ∀z∈core U,0≤planarOrientation u v z)
    (occupied : ∃z∈layer (core U), z∈convexHull ℝ ({u,v,d}:Set Pt)) :
    ∃w∈layer (core U),w∈convexHull ℝ ({u,v,d}:Set Pt) ∧
      IsHole V ({u,v,w}:Finset Pt) := by
  let C := layer (core U)
  let T := convexHull ℝ ({u,v,d}:Set Pt)
  let S := C.filter (·∈T)
  obtain ⟨z,zc,zt⟩ := occupied
  obtain ⟨w,ws,minimal⟩ := exists_min_image S (planarOrientation u v) ⟨z,mem_filter.mpr ⟨zc,zt⟩⟩
  obtain ⟨wc,wt⟩ := mem_filter.mp ws
  have wu : w∈core U := (mem_filter.mp wc).1
  have du := (mem_sdiff.mp dc).1
  have uh : u∈U := (mem_filter.mp ub).1
  have vh : v∈U := (mem_filter.mp vb).1
  have wU := (mem_sdiff.mp wu).1
  have dU := (mem_sdiff.mp du).1
  have dw : d≠w := fun e => (mem_sdiff.mp dc).2 (e ▸ wc)
  have du' : d≠u := fun e => (mem_sdiff.mp du).2 (e ▸ ub)
  have dv' : d≠v := fun e => (mem_sdiff.mp du).2 (e ▸ vb)
  have wu' : w≠u := fun e => (mem_sdiff.mp wu).2 (e ▸ ub)
  have wv' : w≠v := fun e => (mem_sdiff.mp wu).2 (e ▸ vb)
  have uv : u≠v := by intro eq; simp [eq,planarOrientation] at area
  have pts := (mem_triangle_iff_sides area).mp wt
  have base := lt_of_le_of_ne pts.1 (orientation_nonzero gp (island.1 uh) (island.1 vh)
    (island.1 wU) uv wu'.symm wv'.symm).symm
  have vw := lt_of_le_of_ne pts.2.1 (orientation_nonzero gp (island.1 vh) (island.1 dU)
    (island.1 wU) dv'.symm wv'.symm dw).symm
  have uw := lt_of_le_of_ne pts.2.2 (orientation_nonzero gp (island.1 dU) (island.1 uh)
    (island.1 wU) du' dw wu'.symm).symm
  have dh : d∈convexHull ℝ (C:Set Pt) := by rw [show C=layer (core U) from rfl,layer_hull]; exact subset_convexHull ℝ _ du
  have no := minimal_vertex_cap (layer_convex (core U)) wc dh dw base
    (show planarOrientation v w d<0 by rw [orientation_swap]; exact neg_neg_of_pos vw)
    (show planarOrientation w u d<0 by rw [orientation_cyclic,orientation_cyclic,orientation_swap]; exact neg_neg_of_pos uw)
    (fun x xc => side x (mem_filter.mp xc).1) wt (fun x xc xt => minimal x (mem_filter.mpr ⟨xc,xt⟩))
  let Q : Finset Pt := {u,v,w}
  have sub : Q⊆U := by
    intro x hx
    have opts : x=u ∨ x=v ∨ x=w := by simpa [Q] using hx
    rcases opts with rfl|rfl|rfl
    · exact uh
    · exact vh
    · exact wU
  have cv := Valtr.small_convex_position gp (sub.trans island.1) (by simp [Q,uv,wu'.symm,wv'.symm])
  refine ⟨w,wc,wt,sub.trans island.1,cv,Set.disjoint_left.mpr ?_⟩
  intro x xv xi
  have hul : convexHull ℝ (Q:Set Pt) ⊆ convexHull ℝ (U:Set Pt) := convexHull_mono (Finset.coe_subset.mpr sub)
  have xU := island.2 x xv (hul (interior_subset xi))
  have xb : x∉layer U := fun h => extreme_outside_interior ((mem_filter.mp h).2) (interior_mono hul xi)
  have xC : x∈convexHull ℝ (C:Set Pt) := by
    rw [show C=layer (core U) from rfl,layer_hull]
    exact subset_convexHull ℝ _ (mem_sdiff.mpr ⟨xU,xb⟩)
  have notIn : x∉Q := fun h => extreme_outside_interior (cv x h) xi
  have nots : x≠u ∧ x≠v ∧ x≠w := by simpa [Q] using notIn
  have signs := (mem_triangle_iff_sides base).mp (by simpa [Q] using interior_subset xi)
  apply no x xC
  exact ⟨lt_of_le_of_ne signs.2.1 (orientation_nonzero gp (island.1 vh) (island.1 wU) xv
    wv'.symm nots.2.1.symm nots.2.2.symm).symm,
    lt_of_le_of_ne signs.2.2 (orientation_nonzero gp (island.1 wU) (island.1 uh) xv
    wu' nots.2.2.symm nots.1.symm).symm⟩

end
end ConvexHoles.Hexagon
