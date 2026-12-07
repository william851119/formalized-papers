import ConvexHoles.CountGrowth
import ConvexHoles.PerspectiveLift

namespace ConvexHoles
open Finset Set Filter
open scoped Classical Topology
noncomputable section

/-- Two distinct collinear endpoints form a hole in their own two-point set. -/
private theorem two_point_hole (A : Finset (Space 1)) (two : A.card=2) : IsHole A A := by
  obtain ⟨u,v,ne,rfl⟩ := Finset.card_eq_two.mp two
  refine ⟨fun _ h => h,?_,?_⟩
  · intro x hx
    apply (extreme_iff_not_in_erase hx).mpr
    rcases Finset.mem_insert.mp hx with rfl|h
    · simp [ne]
    · obtain rfl := Finset.mem_singleton.mp h
      simp [ne,ne.symm]
  · let f := EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin 1)
    have surj : Function.Surjective f := fun r => ⟨EuclideanSpace.single 0 r,by simp [f,EuclideanSpace.proj,EuclideanSpace.single_apply]⟩
    let l := min (f u) (f v)
    let h := max (f u) (f v)
    have sub : convexHull ℝ (({u,v} : Finset (Space 1)) : Set _)⊆f ⁻¹' Set.Icc l h := by
      apply convexHull_min _ ((convex_Icc ..).linear_preimage f.toLinearMap)
      intro x hx
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|h'
      · exact ⟨min_le_left ..,le_max_left ..⟩
      · obtain rfl := h'
        exact ⟨min_le_right ..,le_max_right ..⟩
    apply Set.disjoint_left.mpr
    intro x hx inside
    have strict := interior_mono sub inside
    rw [f.interior_preimage surj,interior_Icc] at strict
    change min (f u) (f v)<f x ∧ f x<max (f u) (f v) at strict
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h'|h' <;> rw [h'] at strict
    · rcases le_total (f u) (f v) with h|h
      · simpa [min_eq_left h] using strict.1
      · simpa [max_eq_left h] using strict.2
    · rcases le_total (f u) (f v) with h|h
      · simpa [max_eq_right h] using strict.2
      · simpa [min_eq_right h] using strict.1

theorem least_segment_count (n : ℕ) : n/2≤leastHoleCount 1 2 n := by
  obtain ⟨V,sz,gp,ex⟩ := leastHoleCount_attained (d:=1) (by decide) 2 n
  rw [←ex,←sz]
  apply slab_count (by decide) (by decide) _ V gp
  intro W many _
  obtain ⟨A,sub,sz,lift_⟩ := cut_holes W 2 many
  exact ⟨A,sz,(mem_holes.mp ((lift_ 2).1 (mem_holes.mpr ⟨sz,two_point_hole A sz⟩))).2⟩

/-- The paper's planar Ω(n²) triangle input follows from the central
projection recurrence and the consecutive-pair count on one line. -/
theorem planar_triangle_count : ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,c*(n:ℝ)^2≤leastHoleCount 2 3 n := by
  have line : HoleCountLower 1 2 1 0 := by
    refine ⟨1/3,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have lower := least_segment_count n
    have arith : n≤3*leastHoleCount 1 2 n := by omega
    have re : (n:ℝ)≤3*(leastHoleCount 1 2 n:ℝ) := by exact_mod_cast arith
    simp only [pow_one,Real.rpow_zero,mul_one]
    linarith
  simpa [HoleCountLower] using holeCountLower_step (by decide : 0<1) (le_refl (0:ℝ)) line

end
end ConvexHoles
