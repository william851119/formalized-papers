import ConvexHoles.InteriorStability
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Module

namespace ConvexHoles
open Set Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each fixed point of the limiting cone is approximated by an explicit
convex combination with the translated point. -/
private theorem approximate_ray_point (y v e : E) (a : ℝ) :
    Tendsto (fun t : ℝ => (y+a • e)+(a/t) • (v-y)) atTop (𝓝 (y+a • e)) := by
  have ratio : Tendsto (fun t : ℝ => a/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x:=y+a • e)).add (ratio.smul_const (v-y))

private theorem ray_point_in_hull {U : Set E} {y : E} (hy : y∈convexHull ℝ U) (v e : E)
    {a t : ℝ} (ha : 0≤a) (ht : 0<t) (at' : a≤t) :
    (y+a • e)+(a/t) • (v-y)∈convexHull ℝ (insert (v+t • e) U) := by
  let s := a/t
  have sn : 0≤s := div_nonneg ha ht.le
  have sl : s≤1 := (div_le_one ht).mpr at'
  have st : s*t=a := div_mul_cancel₀ _ ht.ne'
  have eq : (y+a • e)+s • (v-y)=(1-s) • y+s • (v+t • e) := by
    rw [smul_add,smul_smul,st,sub_smul,one_smul,smul_sub]
    abel
  rw [eq]
  exact (convex_convexHull ℝ _) (convexHull_mono (subset_insert _ _) hy)
    (subset_convexHull _ _ (mem_insert ..)) (sub_nonneg.mpr sl) sn (by ring)

/-- Lemma 7(a), before taking the maximum over finite choices. -/
theorem cone_approximation {U V : Set E} {u e : E} (vne : V.Nonempty)
    (inside : u∈interior (above e (convexHull ℝ U))) :
    ∀ᶠ t : ℝ in atTop, u∈convInterior (U∪translate V (t • e)) := by
  obtain ⟨v,hv⟩ := vne
  obtain ⟨b,ub,whole⟩ := exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.mp inside)
  have verts (i) : b i ∈ above e (convexHull ℝ U) := whole (subset_convexHull _ _ (mem_range_self i))
  choose y hy a ha eq using verts
  let near (t : ℝ) (i) := (y i+a i • e)+(a i/t) • (v-y i)
  have move (i) : Tendsto (fun t => near t i) atTop (𝓝 (b i)) := by
    rw [eq i]
    exact approximate_ray_point ..
  have persists := hull_interior_eventually (fun i => b i) near u (fun _ => u) ub move tendsto_const_nhds
  have sufficient : ∀ᶠ t : ℝ in atTop, ∀ i, a i≤t := by
    rw [Filter.eventually_all]; exact fun i => eventually_ge_atTop _
  filter_upwards [persists,sufficient,eventually_gt_atTop (0:ℝ)] with t h enough pos
  apply interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)) h
  rintro _ ⟨i,rfl⟩
  apply convexHull_mono _ (ray_point_in_hull (hy i) v e (ha i) pos (enough i))
  exact insert_subset (Or.inr ⟨v,hv,rfl⟩) subset_union_left

end
end ConvexHoles
