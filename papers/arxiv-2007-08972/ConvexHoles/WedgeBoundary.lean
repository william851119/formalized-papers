import ConvexHoles.WedgeEnds

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The bottommost sector has the downward unbounded interval on the
vertical cut, with the maximal backwards slope as its other boundary. -/
theorem lower_wedge_boundary {A : Finset (Space 2)} (gp : GeneralPosition A) {c v : Space 2}
    (hc : c∈A) (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0)
    (vR : v∈forwardRays A c) (lowest : ∀a∈forwardRays A c,raySlope c v≤raySlope c a) :
    ∃u∈A,u 0<c 0 ∧ raySlope c v<raySlope c u ∧
      (∀a∈A,a 0<c 0 → raySlope c a≤raySlope c u) ∧
      (∀p : Space 2,c 0<p 0 → (p∈planarWedge c u v ↔ raySlope c p≤raySlope c v)) := by
  obtain ⟨va,vr⟩ := mem_filter.mp vR
  have cv : c≠v := fun eq => vr.ne (congrArg (fun t : Space 2 => t 0) eq)
  obtain ⟨a,ha,neg⟩ := (inner_splits_each_line gp hc va cv inner).2
  have na : a≠c := fun eq => by subst a; simp at neg
  have al : a 0<c 0 := by
    by_contra! hi
    have gt := hi.lt_of_ne (clear a ha na).symm
    rw [orientation_swap c a v] at neg
    have low := (orientation_pos_iff_slope_lt gt vr).mp (neg_neg_iff_pos.mp neg)
    exact (lowest _ (mem_filter.mpr ⟨ha,gt⟩)).not_gt low
  have high : raySlope c v<raySlope c a := by
    rw [orientation_eq_slope_difference vr.ne al.ne.symm] at neg
    have left := mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr al)
    exact sub_pos.mp ((mul_neg_iff.mp neg).resolve_left (fun p => left.not_gt p.1)).2
  let B := A.filter (fun a => a 0<c 0)
  obtain ⟨u,ub,maximal⟩ := exists_max_image B (raySlope c) ⟨a,mem_filter.mpr ⟨ha,al⟩⟩
  obtain ⟨ua,ul⟩ := mem_filter.mp ub
  have vu := high.trans_le (maximal a (mem_filter.mpr ⟨ha,al⟩))
  have ori : 0<planarOrientation c u v := by
    rw [orientation_eq_slope_difference ul.ne.symm vr.ne]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr)) (sub_neg.mpr vu)
  refine ⟨u,ua,ul,vu,fun a ha hl => maximal a (mem_filter.mpr ⟨ha,hl⟩),?_⟩
  intro p pr
  have negative := mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr pr)
  rw [mem_wedge_iff_sides ori,orientation_eq_slope_difference ul.ne.symm pr.ne,
    orientation_eq_slope_difference pr.ne vr.ne,
    mul_nonneg_iff_of_pos_left (mul_pos (sub_pos.mpr pr) (sub_pos.mpr vr)),sub_nonneg]
  exact ⟨And.right,fun h => ⟨mul_nonneg_of_nonpos_of_nonpos negative.le (sub_nonpos.mpr (h.trans vu.le)),h⟩⟩

/-- A nonextreme center has points strictly to its right, even when it
is the rightmost nonextreme point of A. -/
theorem forwardRays_nonempty {A : Finset (Space 2)} {c : Space 2} (hc : c∈A)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) : (forwardRays A c).Nonempty := by
  by_contra empty
  apply inner
  apply vertex_of_strict_max A (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap hc
  intro x hx ne
  exact lt_of_le_of_ne (le_of_not_gt (fun right => empty ⟨x,mem_filter.mpr ⟨hx,right⟩⟩)) (clear x hx ne)

end
end ConvexHoles
