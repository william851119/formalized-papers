import ConvexHoles.WedgeOrder
import ConvexHoles.ExposedPair

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

theorem inner_splits_each_line {A : Finset (Space 2)} (gp : GeneralPosition A) {c u : Space 2}
    (hc : c∈A) (hu : u∈A) (cu : c≠u) (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ) :
    (∃p∈A,0<planarOrientation c u p) ∧ ∃q∈A,planarOrientation c u q<0 := by
  let h := orientationHeight c u
  have hc₀ : h c=0 := by simp [h]
  have hu₀ : h u=0 := by simp [h]
  have zero (x) (mem : x∈A) (eq : h x=0) : x=c ∨ x=u := by
    by_contra! ord
    exact orientation_nonzero gp hc hu mem cu ord.1.symm ord.2.symm (by simpa [h] using eq)
  have one := inner_has_positive_height hc inner cu h hc₀ hu₀ zero
  have two := inner_has_positive_height hc inner cu (-h) (by simp [hc₀]) (by simp [hu₀])
    (fun x hx eq => zero x hx (by simpa using eq))
  exact ⟨by simpa [h] using one,by simpa [h] using two⟩

private theorem mul_nonneg_at_neg {a b : ℝ} (neg : a<0) : 0≤a*b ↔ b≤0 := by
  simp [mul_nonneg_iff,neg.le,not_le.mpr neg]

/-- The topmost forward ray has a clockwise predecessor on the left of
the center. This ray and the topmost ray bound a convex wedge that meets
the entire unbounded upper interval of the vertical dividing line. -/
theorem upper_wedge_boundary {A : Finset (Space 2)} (gp : GeneralPosition A) {c v : Space 2}
    (hc : c∈A) (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0)
    (vR : v∈forwardRays A c) (highest : ∀a∈forwardRays A c,raySlope c a≤raySlope c v) :
    ∃u∈A,u 0<c 0 ∧ raySlope c u<raySlope c v ∧
      (∀a∈A,a 0<c 0 → raySlope c u≤raySlope c a) ∧
      (∀p : Space 2,c 0<p 0 → (p∈planarWedge c v u ↔ raySlope c v≤raySlope c p)) := by
  obtain ⟨va,vr⟩ := mem_filter.mp vR
  have cv : c≠v := fun eq => vr.ne (congrArg (fun t : Space 2 => t 0) eq)
  obtain ⟨a,ha,pos⟩ := (inner_splits_each_line gp hc va cv inner).1
  have na : a≠c := fun eq => by subst a; simp at pos
  have al : a 0<c 0 := by
    by_contra! hi
    have gt := hi.lt_of_ne (clear a ha na).symm
    exact (highest _ (mem_filter.mpr ⟨ha,gt⟩)).not_gt ((orientation_pos_iff_slope_lt vr gt).mp pos)
  have low : raySlope c a<raySlope c v := by
    rw [orientation_eq_slope_difference vr.ne al.ne.symm] at pos
    have neg := mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr al)
    exact sub_neg.mp ((mul_pos_iff.mp pos).resolve_left (fun p => neg.not_gt p.1)).2
  let B := A.filter (fun a => a 0<c 0)
  obtain ⟨u,ub,minimal⟩ := exists_min_image B (raySlope c) ⟨a,mem_filter.mpr ⟨ha,al⟩⟩
  obtain ⟨ua,ul⟩ := mem_filter.mp ub
  have uv := (minimal a (mem_filter.mpr ⟨ha,al⟩)).trans_lt low
  have ori : 0<planarOrientation c v u := by
    rw [orientation_eq_slope_difference vr.ne ul.ne.symm]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr ul)) (sub_neg.mpr uv)
  refine ⟨u,ua,ul,uv,fun a ha hl => minimal a (mem_filter.mpr ⟨ha,hl⟩),?_⟩
  intro p pr
  rw [mem_wedge_iff_sides ori,orientation_eq_slope_difference vr.ne pr.ne,
    orientation_eq_slope_difference pr.ne ul.ne.symm,
    mul_nonneg_iff_of_pos_left (mul_pos (sub_pos.mpr vr) (sub_pos.mpr pr)),
    mul_nonneg_at_neg (mul_neg_of_pos_of_neg (sub_pos.mpr pr) (sub_neg.mpr ul)),sub_nonneg,sub_nonpos]
  exact ⟨And.left,fun h => ⟨h,uv.le.trans h⟩⟩

end
end ConvexHoles
