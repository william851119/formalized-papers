import ConvexHoles.WedgeBoundary

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The upper unbounded interval of the separating line belongs to a
primitive sector with one forward and one backward left-set boundary. -/
theorem upper_index_sector {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition A)
    (ca : c∈A) (apart : ∀x∈B,c 0<x 0)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) :
    ∃u∈A,∃v∈A,u 0<c 0 ∧ c 0<v 0 ∧
      (∀x∈A,x∈planarWedge c v u → x=c ∨ x=v ∨ x=u) ∧
      ∀ x∈wedgeOccupants A B c 0,x∈planarWedge c v u := by
  obtain ⟨v,vR,extreme⟩ := exists_max_image _ (raySlope c) (forwardRays_nonempty ca inner clear)
  obtain ⟨u,ua,ul,ord,back,forward⟩ := upper_wedge_boundary gp ca inner clear vR extreme
  obtain ⟨va,vr⟩ := mem_filter.mp vR
  have ori : 0<planarOrientation c v u := by
    rw [orientation_eq_slope_difference vr.ne ul.ne.symm]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr ul)) (sub_neg.mpr ord)
  refine ⟨u,ua,v,va,ul,vr,?_,?_⟩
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
  · intro x hx
    obtain ⟨xb,xi⟩ := mem_filter.mp hx
    exact (forward x (apart x xb)).mpr ((wedgeIndex_zero vR extreme).mp xi)

/-- The lower unbounded interval of the separating line belongs to a
primitive sector with one forward and one backward left-set boundary. -/
theorem lower_index_sector {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition A)
    (ca : c∈A) (apart : ∀x∈B,c 0<x 0)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) :
    ∃u∈A,∃v∈A,u 0<c 0 ∧ c 0<v 0 ∧
      (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) ∧
      ∀ x∈wedgeOccupants A B c (forwardRays A c).card,x∈planarWedge c u v := by
  obtain ⟨v,vR,extreme⟩ := exists_min_image _ (raySlope c) (forwardRays_nonempty ca inner clear)
  obtain ⟨u,ua,ul,ord,back,forward⟩ := lower_wedge_boundary gp ca inner clear vR extreme
  obtain ⟨va,vr⟩ := mem_filter.mp vR
  have ori : 0<planarOrientation c u v := by
    rw [orientation_eq_slope_difference ul.ne.symm vr.ne]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr)) (sub_neg.mpr ord)
  refine ⟨u,ua,v,va,ul,vr,?_,?_⟩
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
  · intro x hx
    obtain ⟨xb,xi⟩ := mem_filter.mp hx
    exact (forward x (apart x xb)).mpr ((wedgeIndex_last vR extreme).mp xi).le

end
end ConvexHoles
