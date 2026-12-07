import ConvexHoles.HexagonFan

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- When an angular interval from x to y omits the right boundary ray b
of the sector containing x, y stays in that same sector. -/
theorem cone_propagates {d a b x y : Pt} (ab : 0<planarOrientation d a b)
    (inside : InCone d a b x) (xy : 0<planarOrientation d x y)
    (nz : planarOrientation d b y≠0) (avoid : ¬InCone d x y b) : InCone d a b y := by
  obtain ⟨ax,xb⟩ := inside
  have by' : planarOrientation d b y<0 := lt_of_le_of_ne (le_of_not_gt (fun h => avoid ⟨xb,h⟩)) nz
  have ident : planarOrientation d a b * planarOrientation d x y =
      planarOrientation d x b*planarOrientation d a y + planarOrientation d a x*planarOrientation d b y := by
    unfold planarOrientation; ring
  have positive : 0<planarOrientation d x b*planarOrientation d a y := by
    have total := mul_pos ab xy
    have neg := mul_neg_of_pos_of_neg ax by'
    linarith
  exact ⟨pos_of_mul_pos_right positive xb.le,by rw [orientation_swap]; exact neg_pos.mpr by'⟩

/-- A point beyond an inner polygon, on a ray through a particular edge,
lies strictly beyond the supporting line of that edge. -/
theorem outside_face {C : Set Pt} {c e d x : Pt} (ch : c∈C) (eh : e∈C)
    (dh : d∈convexHull ℝ C) (outside : x∉convexHull ℝ C)
    (order : 0<planarOrientation d c e) (cone : InCone d c e x) :
    planarOrientation c e x<0 := by
  by_contra! below
  have inT := (mem_triangle_iff_sides order).mpr ⟨cone.1.le,below,by rw [orientation_cyclic]; exact cone.2.le⟩
  apply outside
  apply convexHull_min (t:=convexHull ℝ C) _ (convex_convexHull ℝ _) inT
  rintro z (rfl|rfl|eq)
  · exact dh
  · exact subset_convexHull ℝ _ ch
  · exact (Set.mem_singleton_iff.mp eq) ▸ subset_convexHull ℝ _ eh

/-- A vacant fan triangle of the next outer layer contains no ray from d
through an inner vertex. The supporting outer edge excludes rays beyond
the finite triangle. -/
theorem vacant_ray {d u v : Pt} {C : Set Pt} (area : 0<planarOrientation d u v)
    (side : ∀ z∈C,0≤planarOrientation u v z)
    (vacant : ∀ z∈C,z∉convexHull ℝ ({d,u,v}:Set Pt)) :
    ∀z∈C,¬InCone d u v z := by
  intro z zc h
  exact vacant z zc ((mem_triangle_iff_sides area).mpr
    ⟨h.1.le,side z zc,by rw [orientation_cyclic]; exact h.2.le⟩)

/-- Over two consecutive vacant outer triangles a single inner edge
bounds all three outer rays. This is the common edge in Valtr's Figure 4. -/
theorem common_face {n : ℕ} [NeZero n] (size : 2≤n) {c : Fin n ↪ Pt}
    (ct : PositiveTurns c) {V : Finset Pt} (gp : GeneralPosition V) (cv : ∀i,c i∈V)
    {d u v w : Pt} (dv : d∈V) (uv : u∈V) (vv : v∈V) (wv : w∈V)
    (du : d≠u) (d_v : d≠v) (dw : d≠w) (dc : ∀i,d≠c i)
    (uc : ∀i,u≠c i) (vc : ∀i,v≠c i) (wc : ∀i,w≠c i)
    (dh : d∈convexHull ℝ (Set.range c))
    (a : 0<planarOrientation d u v) (b : 0<planarOrientation d v w)
    (emptyA : ∀i,¬InCone d u v (c i)) (emptyB : ∀i,¬InCone d v w (c i)) :
    ∃i, InCone d (c i) (c (successor i)) u ∧ InCone d (c i) (c (successor i)) v ∧
      InCone d (c i) (c (successor i)) w := by
  obtain ⟨i,first⟩ := fan_ray gp cv dv uv du dc uc dh
  have ab : 0<planarOrientation d (c i) (c (successor i)) := by
    rw [orientation_cyclic]
    exact lt_of_le_of_ne (edge_side size ct i dh) (orientation_nonzero gp (cv i) (cv _) dv
      (c.injective.ne (successor_ne size i).symm) (dc i).symm (dc _).symm).symm
  have sec := cone_propagates ab first a (orientation_nonzero gp dv (cv _) vv (dc _) d_v (vc _).symm) (emptyA _)
  exact ⟨i,first,sec,cone_propagates ab sec b
    (orientation_nonzero gp dv (cv _) wv (dc _) dw (wc _).symm) (emptyB _)⟩

end
end ConvexHoles.Hexagon
