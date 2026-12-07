import ConvexHoles.HexagonCap
import ConvexHoles.HexagonAnnulus

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- For a point in the fan beyond the outer edge, replacing the central
vertex by any vertex inside that fan triangle preserves sector membership. -/
theorem occupied_sector {d u v c x : Pt} (cone : InCone d u v x)
    (front : planarOrientation u v x<0) (inT : c∈convexHull ℝ ({d,u,v}:Set Pt))
    (left : planarOrientation v c x≠0) (right : planarOrientation c u x≠0) :
    x∈threeSector v c u := by
  have vu : 0<planarOrientation v u x := by
    rw [orientation_cyclic,orientation_swap u v x]; exact neg_pos.mpr front
  have l : 0≤planarOrientation x v c := by
    apply hull_on_left _ inT
    rintro z (rfl|rfl|eq)
    · rw [←orientation_cyclic]; exact cone.2.le
    · rw [←orientation_cyclic,←orientation_cyclic]; exact vu.le
    · simp [Set.mem_singleton_iff.mp eq]
  have r : 0≤planarOrientation u x c := by
    apply hull_on_left _ inT
    rintro z (rfl|rfl|eq)
    · rw [←orientation_cyclic]; exact cone.1.le
    · simp
    · rw [Set.mem_singleton_iff.mp eq,←orientation_cyclic]; exact vu.le
  exact ⟨lt_of_le_of_ne ((orientation_cyclic x v c) ▸ l) left.symm,vu,
    lt_of_le_of_ne ((orientation_cyclic c u x).symm ▸ r) right.symm⟩

def sArea (s : ℝ) (a b z : Pt) := s*planarOrientation a b z

theorem s_cycle (s : ℝ) (a b z : Pt) : sArea s a b z=sArea s b z a := by
  unfold sArea; rw [orientation_cyclic a b z]

theorem s_swap (s : ℝ) (a b z : Pt) : sArea s a b z= -sArea s b a z := by
  unfold sArea; rw [orientation_cyclic a b z,orientation_swap b a z]; ring

/-- Extrapolating through u away from d and c increases every oriented
height strictly higher at u than at c and at least as high as at d. -/
private theorem past_height {s : ℝ} {d u c x : Pt} (area : 0<sArea s u d c)
    (turn : 0<sArea s d u x) (back : 0<sArea s u c x) (a b : Pt)
    (dh : sArea s a b d≤sArea s a b u) (ch : sArea s a b c≤sArea s a b u)
    (strict : sArea s a b d<sArea s a b u ∨ sArea s a b c<sArea s a b u) :
    sArea s a b u<sArea s a b x := by
  have algebra : sArea s u d c*(sArea s a b x-sArea s a b u)=
      sArea s c u x*(sArea s a b d-sArea s a b u)+sArea s u d x*(sArea s a b c-sArea s a b u) := by
    unfold sArea planarOrientation; ring
  have neg₁ : sArea s c u x<0 := by rw [s_swap]; exact neg_neg_of_pos back
  have neg₂ : sArea s u d x<0 := by rw [s_swap]; exact neg_neg_of_pos turn
  apply sub_pos.mp
  apply pos_of_mul_pos_right (a:=sArea s u d c) _ area.le
  rw [algebra]
  rcases strict with first|second
  · exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg neg₁ (sub_neg.mpr first))
      (mul_nonneg_of_nonpos_of_nonpos neg₂.le (sub_nonpos.mpr ch))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos neg₁.le (sub_nonpos.mpr dh))
      (mul_pos_of_neg_of_neg neg₂ (sub_neg.mpr second))

theorem adjacent_sector {s : ℝ} {d a u c x : Pt} (du : 0<sArea s a u d)
    (cu : 0<sArea s a u c) (area : 0<sArea s u d c)
    (inside : c∈convexHull ℝ ({a,u,d}:Set Pt))
    (turn : 0<sArea s d u x) (back : 0<sArea s u c x) :
    0<sArea s u a x ∧ 0<sArea s c a x := by
  have zero (a b) : sArea s a b a=0 := by simp [sArea]
  have z : sArea s u a u=0 := zero _ _
  have ud : sArea s u a d<0 := by rw [s_swap]; exact neg_neg_of_pos du
  have uc : sArea s u a c<0 := by rw [s_swap]; exact neg_neg_of_pos cu
  have right := past_height area turn back u a (z ▸ ud.le) (z ▸ uc.le) (Or.inl (z ▸ ud))
  have edge : sArea s d u a<0 := by rw [s_swap,s_cycle s u d a,s_cycle s d a u]; exact neg_neg_of_pos du
  let F : Pt →ᵃ[ℝ] ℝ := s • orientationHeight d u
  have bounds : ({a,u,d}:Set Pt)⊆ F ⁻¹' Set.Ici (sArea s d u a) := by
    intro y ys
    change sArea s d u a≤s*orientationHeight d u y
    rw [orientationHeight_apply]
    change sArea s d u a≤sArea s d u y
    rcases ys with rfl|rfl|e
    · rfl
    · simpa [sArea] using edge.le
    · simpa [Set.mem_singleton_iff.mp e,sArea] using edge.le
  have higher : sArea s d u a≤sArea s d u c := by
    have v : sArea s d u a≤F c := convexHull_min bounds ((convex_Ici _).affine_preimage F) inside
    simpa [F,sArea] using v
  have equal : sArea s c a u-sArea s c a d=sArea s d u c-sArea s d u a := by
    unfold sArea planarOrientation; ring
  have ac : 0<sArea s c a u := (s_cycle s c a u).symm ▸ cu
  have second := past_height area turn back c a (by linarith) ((zero c a) ▸ ac.le) (Or.inr ((zero c a) ▸ ac))
  exact ⟨z ▸ right,ac.trans second⟩

/-- For a vacant sector, a ray between u and v beyond their common edge
lies in one of the two neighboring three-sectors or the middle four-sector.
Both orientations of the adjacent fan triangles are included. -/
theorem vacancy_cover {d a u v b l r x : Pt}
    (leftTriangle : l∈convexHull ℝ ({a,u,d}:Set Pt)) (rightTriangle : r∈convexHull ℝ ({b,v,d}:Set Pt))
    (leftOuter : 0<planarOrientation a u d ∧ 0<planarOrientation a u l)
    (leftInner : 0<planarOrientation u d l)
    (rightOuter : planarOrientation b v d<0 ∧ planarOrientation b v r<0)
    (rightInner : planarOrientation v d r<0)
    (cone : InCone d u v x) (front : planarOrientation u v x<0)
    (lc : planarOrientation l u x≠0) (rc : planarOrientation v r x≠0) :
    x∈threeSector u l a ∨ x∈quadrilateralSector v r l u ∨ x∈threeSector b r v := by
  have flip (a b : Pt) : planarOrientation a b x= -planarOrientation b a x := by
    rw [orientation_cyclic a b x,orientation_swap b a x]
  by_cases low : 0<planarOrientation l u x
  · by_cases high : 0<planarOrientation v r x
    · exact Or.inr (Or.inl ⟨high,by rw [flip]; exact neg_pos.mpr front,low⟩)
    · have neg := lt_of_le_of_ne (le_of_not_gt high) rc
      have out := adjacent_sector (s:=-1) (d:=d) (a:=b) (u:=v) (c:=r) (x:=x)
        (by simpa [sArea] using rightOuter.1) (by simpa [sArea] using rightOuter.2)
        (by simpa [sArea] using rightInner) rightTriangle
        (by have e := cone.2; rw [orientation_swap] at e; simpa [sArea] using e)
        (by simpa [sArea] using neg)
      apply Or.inr; apply Or.inr
      have f : planarOrientation v b x<0 ∧ planarOrientation r b x<0 := by simpa [sArea] using out
      exact ⟨by rw [flip]; exact neg_pos.mpr f.2,by rw [flip]; exact neg_pos.mpr f.1,
        by rw [flip]; exact neg_pos.mpr neg⟩
  · have neg := lt_of_le_of_ne (le_of_not_gt low) lc
    have ul : 0<planarOrientation u l x := by rw [flip]; exact neg_pos.mpr neg
    have out := adjacent_sector (s:=1) (d:=d) (a:=a) (u:=u) (c:=l) (x:=x)
      (by simpa [sArea] using leftOuter.1) (by simpa [sArea] using leftOuter.2)
      (by simpa [sArea] using leftInner) leftTriangle (by simpa [sArea] using cone.1) (by simpa [sArea] using ul)
    exact Or.inl ⟨ul,by simpa [sArea] using out.1,by simpa [sArea] using out.2⟩

end
end ConvexHoles.Hexagon
