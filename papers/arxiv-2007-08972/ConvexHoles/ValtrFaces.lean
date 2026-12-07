import ConvexHoles.PentagonIslands

namespace ConvexHoles.Valtr
open Finset Set
open scoped Classical
noncomputable section

variable {d : ℕ} {G U Y : Finset (Space d)} (f : Space d →ₗ[ℝ] ℝ) (t : ℝ)

/-- On a one-sided convex hull the section in the cutting hyperplane
is precisely the hull of its vertices on that hyperplane. -/
theorem face_of_cut (onFace : ∀ x∈G, f x=t) (above : ∀ x∈U, t<f x) :
    IsExtreme ℝ (convexHull ℝ (↑(G∪U):Set (Space d))) (convexHull ℝ (G:Set (Space d))) := by
  let H := convexHull ℝ (G:Set (Space d))
  have flat : H ⊆ {x | f x=t} := convexHull_min (fun x hx => onFace x hx)
    (convex_hyperplane f.isLinear t)
  let O : Set (Space d) := {x | t<f x} ∪ H
  have side {x : Space d} (hx : x∈O) : t≤f x :=
    hx.elim (fun h => (show t<f x from h).le) (fun h => (flat h).ge)
  have cv : Convex ℝ O := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb sum
    by_cases lx : t<f x
    · left
      change t<f (a • x + b • y)
      simp only [map_add,map_smul,smul_eq_mul]
      nlinarith only [mul_pos ha (sub_pos.mpr lx),mul_nonneg hb.le (sub_nonneg.mpr (side hy)),
        congrArg (fun s : ℝ => s*t) sum]
    by_cases ly : t<f y
    · left
      change t<f (a • x + b • y)
      simp only [map_add,map_smul,smul_eq_mul]
      nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr (side hx)),mul_pos hb (sub_pos.mpr ly),
        congrArg (fun s : ℝ => s*t) sum]
    exact Or.inr ((convex_convexHull ℝ _ ) (hx.resolve_left lx) (hy.resolve_left ly) ha.le hb.le sum)
  have hull : convexHull ℝ (↑(G∪U):Set (Space d)) ⊆ O := by
    apply convexHull_min _ cv
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => Or.inr (subset_convexHull ℝ _ h)) (fun h => Or.inl (above _ h))
  refine ⟨convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (Finset.subset_union_left)),?_⟩
  intro x hx y hy z hz mid
  apply (hull hx).resolve_left
  intro lt
  obtain ⟨a,b,ha,hb,sum,e⟩ := mid
  have ze := flat hz
  change f z=t at ze
  have eq := congrArg f e
  simp only [map_add,map_smul,smul_eq_mul,ze] at eq
  nlinarith only [eq,mul_pos ha (sub_pos.mpr lt),mul_nonneg hb.le (sub_nonneg.mpr (side (hull hy))),
    congrArg (fun s : ℝ => s*t) sum]

/-- A cut retains the original outer vertices and promotes the selected
vertices of the exposed inner face. -/
theorem cut_convex_position (outer : ConvexPosition Y) (inner : ConvexPosition G)
    (inside : (G:Set (Space d))⊆convexHull ℝ (Y:Set (Space d))) (outside : U⊆Y)
    (flat : ∀ x∈G, f x=t) (above : ∀ x∈U, t<f x) : ConvexPosition (G∪U) := by
  have hull : convexHull ℝ (↑(G∪U):Set (Space d)) ⊆ convexHull ℝ (Y:Set (Space d)) := by
    apply convexHull_min _ (convex_convexHull ..)
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => inside h) (fun h => subset_convexHull ℝ _ (outside h))
  intro x hx
  rcases Finset.mem_union.mp hx with gx|ux
  · exact (face_of_cut f t flat above).extremePoints_subset_extremePoints (inner x gx)
  · exact inter_extremePoints_subset_extremePoints_of_subset hull
      ⟨subset_convexHull ℝ _ hx,outer x (outside ux)⟩

end
end ConvexHoles.Valtr
