import ConvexHoles.ChartHole.StrictLift
import ConvexHoles.ChartHole.ScaleBox

namespace ChartHole
open ConvexHoles Finset Set Function
open scoped Classical
noncomputable section

/-- The mass assigned to any nonempty group of vertices in a positive
projected simplex representation must lift its barycentre above the whole
previous height band. This uses the exact `GoodHeight` property. -/
theorem simplex_scale {d : ℕ} {ι : Type} [Fintype ι]
    (R : Fin d → Finset ℝ) (three : ∀ j, ∃ a ∈ R j, ∃ b ∈ R j, ∃ c ∈ R j, a < b ∧ b < c)
    {Q : Finset (Space (d+1))} {t H : ℝ} (ok : GoodHeight Q Q (axis d) t)
    (grid : ∀ x : Space d, (∀ j, x j ∈ R j) → appendHeight x 0 ∈ Q ∧ appendHeight x H ∈ Q)
    (v : ι → Space d) (vg : ∀ i j, v i j ∈ R j) (ind : AffineIndependent ℝ v)
    (w : ι → ℝ) (wp : ∀ i, 0 < w i) (ws : ∑ i, w i = 1) (p : Space d)
    (pg : ∀ j, p j ∈ R j) (bar : ∑ i, w i • v i = p) (B : Finset ι) (hit : B.Nonempty) :
    H < (∑ i ∈ B, w i)*t := by
  classical
  obtain ⟨F, fp⟩ := simplexFrame_exists v ind w ws p bar
  choose lo lg mid mg hi hg lm mh using three
  let m : Space d := WithLp.toLp 2 mid
  let test := withAxes F.axes p m
  let matchAt (x : Space (d+1)) (i : ι) := ∀ j ∈ F.axes, x j.castSucc = v i j
  let A := Q.filter (fun x => x (Fin.last d) = 0 ∧ ∃ i ∉ B, matchAt x i)
  let C := Q.filter (fun x => x (Fin.last d) = 0 ∧ ∃ i ∈ B, matchAt x i)
  have ct : C.Nonempty := by
    obtain ⟨i,h⟩ := hit
    exact ⟨appendHeight (v i) 0, Finset.mem_filter.mpr ⟨(grid _ (vg i)).1, by simp,
      i, h, fun j _ => appendHeight_castSucc ..⟩⟩
  have tg : ∀ j, test j ∈ R j := by
    intro j
    by_cases h : j ∈ F.axes <;> simp [test, h, m, pg, mg]
  have inHor : test ∈ convInterior (dropHeight d '' ((A : Set _) ∪ (C : Set _))) := by
    apply padded_interior F R (WithLp.toLp 2 lo) m (WithLp.toLp 2 hi) lg hg lm mh vg p
      (fun i => fp ▸ wp i)
    intro i x xg same
    refine ⟨appendHeight x 0, ?_, dropHeight_append ..⟩
    have valid : matchAt (appendHeight x 0) i := fun j hj => (appendHeight_castSucc ..).trans (same _ hj)
    by_cases b : i ∈ B
    · exact Or.inr (Finset.mem_filter.mpr ⟨(grid x xg).1, by simp, i, b, valid⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨(grid x xg).1, by simp, i, b, valid⟩)
  obtain ⟨z, hz, ins⟩ := goodHeight_strict_lift ok (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    ct test (grid _ tg).2 inHor
  let sumB : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ B, LinearMap.proj i
  let plane := (evCoord (Fin.last d)).toAffineMap -
    t • (sumB.toAffineMap.comp (F.weights.comp (dropHeight d).toLinearMap.toAffineMap))
  have value (x : Space (d+1)) : plane x = x (Fin.last d) - t * ∑ i ∈ B, F.weights (dropHeight d x) i := by
    simp [plane, sumB]
  have fiber (x : Space (d+1)) (i : ι) (h : matchAt x i) : F.weights (dropHeight d x) = Pi.single i 1 :=
    (F.depends _ _ h).trans (F.atVertex i)
  have graph : ((A : Set _) ∪ translate (C : Set _) (t • axis d)) ⊆ plane ⁻¹' ({0} : Set ℝ) := by
    intro x h
    change plane x = 0
    rcases h with ha | ⟨y,hy,rfl⟩
    · obtain ⟨_, za, i, ib, eq⟩ := Finset.mem_filter.mp ha
      rw [value, za, fiber x i eq]
      simp [Pi.single_apply, ib]
    · obtain ⟨_, zy, i, ib, eq⟩ := Finset.mem_filter.mp hy
      have yform : y + t • axis d = appendHeight (dropHeight d y) t := by
        ext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [zy, axis]
        · simp [axis, Fin.castSucc_ne_last, dropHeight]
      change plane (y + t • axis d) = 0
      rw [value, yform, dropHeight_append, appendHeight_last,
        fiber y i eq]
      simp [Pi.single_apply, ib]
  have zero : plane (appendHeight test z) = 0 :=
    convexHull_min graph ((convex_singleton (0:ℝ)).affine_preimage plane) ins
  have wt : F.weights test = w := (F.depends _ p (fun j h => by simp [test,h])).trans fp
  rw [value, appendHeight_last, dropHeight_append, wt, sub_eq_zero] at zero
  linarith [mul_comm t (∑ i ∈ B, w i)]

end
end ChartHole
