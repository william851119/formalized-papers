import ConvexHoles.HexagonSectorCover

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

theorem signed_triangle {s : ℝ} (sgn : s=1 ∨ s= -1) {a b c z : Pt}
    (area : 0<sArea s a b c) :
    z∈convexHull ℝ ({a,b,c}:Set Pt) ↔
      0≤sArea s a b z ∧ 0≤sArea s b c z ∧ 0≤sArea s c a z := by
  rcases sgn with rfl|rfl
  · simpa [sArea] using mem_triangle_iff_sides (p:=z) (by simpa [sArea] using area : 0<planarOrientation a b c)
  have eq : ({a,b,c}:Set Pt)={c,b,a} := by ext y; simp; tauto
  have flip (u v x : Pt) : planarOrientation u v x= -planarOrientation v u x := by unfold planarOrientation; ring
  have pos : 0<planarOrientation c b a := by
    rw [flip c b a,←orientation_cyclic a b c]
    simpa [sArea] using area
  rw [eq,mem_triangle_iff_sides pos]
  simp only [sArea,neg_one_mul]
  rw [flip c b z,flip b a z,flip a c z]
  tauto

/-- In a vacant outer fan triangle, the near endpoint of the intersected
inner edge comes after every vertex of the inner layer in the preceding
triangle. Angular order is measured in either cyclic direction. -/
private theorem before_endpoint {s : ℝ} (sgn : s=1 ∨ s= -1) {d c e u l : Pt}
    (edge : 0<sArea s d c e) (support : 0≤sArea s c e l)
    (cu : 0<sArea s d c u) (ue : 0<sArea s d u e) (lu : 0<sArea s d l u)
    (outside : l≠c → l∉convexHull ℝ ({d,c,e}:Set Pt)) : 0≤sArea s d l c := by
  by_contra! negative
  have ne : l≠c := by intro eq; simp [eq,sArea] at negative
  have cl : 0<sArea s d c l := by
    rw [s_cycle s d c l,s_swap s c l d,←s_cycle s d l c]; exact neg_pos.mpr negative
  have id : sArea s d c u*sArea s d l e =
      sArea s d l u*sArea s d c e+sArea s d c l*sArea s d u e := by unfold sArea planarOrientation; ring
  have le : 0<sArea s d l e := pos_of_mul_pos_right (id ▸ add_pos (mul_pos lu edge) (mul_pos cl ue)) cu.le
  exact outside ne ((signed_triangle sgn edge).mpr ⟨cl.le,support,(s_cycle s e d l).symm ▸ le.le⟩)

/-- A neighbor apex l cutting off an empty triangle a,u,l places the
inner edge endpoint c inside d,l,u. This supplies the sector comparison
between the chosen apexes and the actual inner edge in Valtr's Figure 4. -/
theorem neighbor_endpoint {s : ℝ} (sgn : s=1 ∨ s= -1) {d a u l c e : Pt}
    (edge : 0<sArea s d c e) (support : 0≤sArea s c e l)
    (cu : 0<sArea s d c u) (ue : 0<sArea s d u e) (lu : 0<sArea s d l u)
    (outer : 0≤sArea s a u c) (la : 0<sArea s l d a) (al : 0<sArea s l a u)
    (outside : l≠c → l∉convexHull ℝ ({d,c,e}:Set Pt))
    (empty : c≠l → c∉convexHull ℝ ({a,u,l}:Set Pt)) :
    c∈convexHull ℝ ({d,l,u}:Set Pt) := by
  obtain rfl|ne := eq_or_ne c l
  · exact subset_convexHull ℝ _ (by simp)
  have lc := before_endpoint sgn edge support cu ue lu outside
  apply (signed_triangle sgn lu).mpr
  refine ⟨lc,?_,(s_cycle s u d c).symm ▸ cu.le⟩
  by_contra! neg
  have ld : sArea s l d c≤0 := by rw [s_swap]; exact neg_nonpos.mpr lc
  have v : 0<sArea s l u d := (s_cycle s d l u) ▸ lu
  have eq : sArea s l u d*sArea s l a c+sArea s l d a*sArea s l u c+sArea s l a u*sArea s l d c=0 := by
    unfold sArea planarOrientation; ring
  have left : 0<sArea s l a c := by
    apply pos_of_mul_pos_right (a:=sArea s l u d) _ v.le
    have h₁ := mul_neg_of_pos_of_neg la neg
    have h₂ := mul_nonpos_of_nonneg_of_nonpos al.le ld
    linarith
  have ul : 0<sArea s u l c := by rw [s_swap]; exact neg_pos.mpr neg
  exact empty ne ((signed_triangle sgn ((s_cycle s l a u) ▸ al)).mpr ⟨outer,ul.le,left.le⟩)

/-- A distinct extreme point of a layer cannot lie in a triangle of its
own hull omitting that point, even when one triangle vertex is deeper. -/
theorem extreme_outside_triangle {C : Finset Pt} (conv : ConvexPosition C) {l d c e : Pt}
    (lc : l∈C) (dh : d∈convexHull ℝ (C:Set Pt)) (cc : c∈C) (ec : e∈C)
    (ld : l≠d) (le : l≠e) (ne : l≠c) : l∉convexHull ℝ ({d,c,e}:Set Pt) := by
  intro inside
  have sub : ({d,c,e}:Set Pt)⊆convexHull ℝ (C:Set Pt) := by
    rintro z (rfl|rfl|eq)
    · exact dh
    · exact subset_convexHull ℝ _ cc
    · exact (Set.mem_singleton_iff.mp eq) ▸ subset_convexHull ℝ _ ec
  have hull := convexHull_min sub (convex_convexHull ℝ _)
  have bad := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset hull ⟨inside,conv l lc⟩)
  simpa [ld,le,ne] using bad

/-- Apply the two-nested-sector comparison to actual layer points and a
previously established empty triangle in the ambient configuration. -/
theorem endpoint_of_empty_apex {s : ℝ} (sgn : s=1 ∨ s= -1) {V C : Finset Pt}
    (gp : GeneralPosition V) (conv : ConvexPosition C) {d a u l c e : Pt}
    (lc : l∈C) (cc : c∈C) (ec : e∈C) (cv : c∈V) (dh : d∈convexHull ℝ (C:Set Pt))
    (ld : l≠d) (ca : c≠a) (c_u : c≠u) (hole : IsHole V ({a,u,l}:Finset Pt))
    (edge : 0<sArea s d c e) (support : 0≤sArea s c e l)
    (cu : 0<sArea s d c u) (ue : 0<sArea s d u e)
    (lu : 0<sArea s d l u) (outer : 0≤sArea s a u c)
    (la : 0<sArea s l d a) (al : 0<sArea s l a u) :
    c∈convexHull ℝ ({d,l,u}:Set Pt) := by
  apply neighbor_endpoint sgn edge support cu ue lu outer la al
  · apply extreme_outside_triangle conv lc dh cc ec ld
    intro eq
    subst e
    have neg : sArea s d l u= -sArea s d u l := by unfold sArea planarOrientation; ring
    linarith
  · intro different inside
    have member := points_in_hole_hull gp hole cv (by simpa using inside)
    simpa [ca,c_u,different] using member

end
end ConvexHoles.Hexagon
