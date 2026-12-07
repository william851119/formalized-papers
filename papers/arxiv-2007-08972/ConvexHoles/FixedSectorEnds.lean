import ConvexHoles.WedgeBoundary

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The upper terminal sector, using a prescribed highest forward ray. -/
theorem upper_index_sector_at {A B : Finset (Space 2)} {c v : Space 2}
    (gp : GeneralPosition A) (ca : c∈A) (apart : ∀x∈B,c 0<x 0)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (vR : v∈forwardRays A c)
    (extreme : ∀a∈forwardRays A c,raySlope c a≤raySlope c v) :
    ∃u∈A,u 0<c 0 ∧ 0<planarOrientation c v u ∧
      (∀x∈A,x∈planarWedge c v u → x=c ∨ x=v ∨ x=u) ∧
      wedgeOccupants A B c 0=B.filter (·∈planarWedge c v u) := by
  obtain ⟨u,ua,ul,ord,back,forward⟩ := upper_wedge_boundary gp ca inner clear vR extreme
  obtain ⟨va,vr⟩ := mem_filter.mp vR
  have ori : 0<planarOrientation c v u := by
    rw [orientation_eq_slope_difference vr.ne ul.ne.symm]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr ul)) (sub_neg.mpr ord)
  refine ⟨u,ua,ul,ori,?_,?_⟩
  · intro x xa xw
    by_cases xc : x=c
    · exact Or.inl xc
    rcases lt_or_gt_of_ne (clear x xa xc) with xl|xr
    · have side := ((mem_wedge_iff_sides ori).mp xw).2
      rw [orientation_eq_slope_difference xl.ne.symm ul.ne.symm,
        mul_nonneg_iff_of_pos_left (mul_pos_of_neg_of_neg (sub_neg.mpr xl) (sub_neg.mpr ul)),
        sub_nonneg] at side
      have same := side.antisymm (back x xa xl)
      exact Or.inr (Or.inr (not_ne_iff.mp (fun ne => raySlope_ne gp ca xa ua xl.ne.symm ul.ne.symm ne same)))
    · have side := (forward x xr).mp xw
      have bound := extreme x (mem_filter.mpr ⟨xa,xr⟩)
      have same := bound.antisymm side
      exact Or.inr (Or.inl (not_ne_iff.mp (fun ne => raySlope_ne gp ca xa va xr.ne vr.ne ne same)))
  · ext x
    simp only [wedgeOccupants,mem_filter]
    exact and_congr_right fun xb=>(wedgeIndex_zero vR extreme).trans (forward x (apart x xb)).symm

/-- The lower terminal sector, using a prescribed lowest forward ray. -/
theorem lower_index_sector_at {A B : Finset (Space 2)} {c v : Space 2}
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (vR : v∈forwardRays A c)
    (extreme : ∀a∈forwardRays A c,raySlope c v≤raySlope c a) :
    ∃u∈A,u 0<c 0 ∧ 0<planarOrientation c u v ∧
      (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) ∧
      wedgeOccupants A B c (forwardRays A c).card=B.filter (·∈planarWedge c u v) := by
  have all := gp
  replace gp := generalPosition_subset gp (Finset.subset_union_left (s₁:=A) (s₂:=B))
  obtain ⟨u,ua,ul,ord,back,forward⟩ := lower_wedge_boundary gp ca inner clear vR extreme
  obtain ⟨va,vr⟩ := mem_filter.mp vR
  have ori : 0<planarOrientation c u v := by
    rw [orientation_eq_slope_difference ul.ne.symm vr.ne]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr)) (sub_neg.mpr ord)
  refine ⟨u,ua,ul,ori,?_,?_⟩
  · intro x xa xw
    by_cases xc : x=c
    · exact Or.inl xc
    rcases lt_or_gt_of_ne (clear x xa xc) with xl|xr
    · have side := ((mem_wedge_iff_sides ori).mp xw).1
      rw [orientation_eq_slope_difference ul.ne.symm xl.ne.symm,
        mul_nonneg_iff_of_pos_left (mul_pos_of_neg_of_neg (sub_neg.mpr ul) (sub_neg.mpr xl)),
        sub_nonneg] at side
      have same := (back x xa xl).antisymm side
      exact Or.inr (Or.inl (not_ne_iff.mp (fun ne => raySlope_ne gp ca xa ua xl.ne.symm ul.ne.symm ne same)))
    · have side := (forward x xr).mp xw
      have bound := extreme x (mem_filter.mpr ⟨xa,xr⟩)
      have same := side.antisymm bound
      exact Or.inr (Or.inr (not_ne_iff.mp (fun ne => raySlope_ne gp ca xa va xr.ne vr.ne ne same)))
  · ext x
    simp only [wedgeOccupants,mem_filter]
    apply and_congr_right
    intro xb
    have xr := sep c ca x xb
    have ne := raySlope_ne all (mem_union_left B ca) (mem_union_right A xb) (mem_union_left B va)
      xr.ne vr.ne (fun eq=>(sep v va x xb).ne (congrArg (fun p : Space 2=>p 0) eq.symm))
    rw [wedgeIndex_last vR extreme,forward x xr]
    exact ⟨le_of_lt,fun l=>l.lt_of_ne ne⟩

end
end ConvexHoles
