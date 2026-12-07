import ConvexHoles.ChartHole.Glue

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

/-- Change the vertical coordinate to `c + s*z`, keeping all other coordinates. -/
def bandFrame (d : ℕ) (s c : ℝ) : Space (d+1) →ᵃ[ℝ] Space (d+1) :=
  AffineMap.id ℝ _ + AffineMap.const ℝ _ (c • axis d) +
    ((s-1) • ((EuclideanSpace.proj (𝕜:=ℝ) (Fin.last d)).toLinearMap.smulRight (axis d))).toAffineMap

@[simp] theorem bandFrame_first (s c : ℝ) (x : Space (d+1)) (i : Fin d) :
    bandFrame d s c x i.castSucc = x i.castSucc := by
  simp [bandFrame,axis,Fin.castSucc_ne_last]

@[simp] theorem bandFrame_last (s c : ℝ) (x : Space (d+1)) :
    bandFrame d s c x (Fin.last d) = c+s*x (Fin.last d) := by
  simp [bandFrame,axis,EuclideanSpace.proj]
  ring

theorem bandFrame_hull (s c : ℝ) (U : Finset (Space (d+1))) :
    bandFrame d s c '' convexHull ℝ (U : Set _) =
    convexHull ℝ ((U.image (bandFrame d s c) : Finset _) : Set _) := by
  rw [Finset.coe_image,AffineMap.image_convexHull]

/-- Pull an upward prism in normalized coordinates back to the chosen side. -/
theorem pull_band_prism (b : Bool) (c : ℝ) (U : Finset (Space (d+1))) (x : Space (d+1))
    (hx : bandFrame d (if b then 1 else -1) c x ∈ above (axis d)
      (convexHull ℝ ((U.image (bandFrame d (if b then 1 else -1) c) : Finset _) : Set _))) :
    x ∈ above (signedAxis d b) (convexHull ℝ (U : Set _)) := by
  let s : ℝ := if b then 1 else -1
  obtain ⟨y,hy,t,ht,eq⟩ := hx
  obtain ⟨z,hz,rfl⟩ := (bandFrame_hull s c U).symm ▸ hy
  refine ⟨z,hz,t,ht,?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h := congrArg (fun p : Space (d+1) => p (Fin.last d)) eq
    cases b <;> simp [s,signedAxis,axis] at h ⊢ <;> linarith
  · have h := congrArg (fun p : Space (d+1) => p j.castSucc) eq
    cases b <;> simpa [s,signedAxis,axis,Fin.castSucc_ne_last] using h

/-- A lower-band estimate in normalized coordinates gives the required prism
test for each selected subconfiguration in the original slab. -/
theorem chart_normalized_prism (b : Bool) (c : ℝ) (L H : Finset (Space (d+1)))
    (rule : ∀ U ⊆ L, ∀ V ⊆ H, ∀ x ∈ L,
      let F := bandFrame d (if b then 1 else -1) c
      F x ∈ convexHull ℝ ((U.image F ∪ V.image F : Finset _) : Set _) →
        F x ∈ above (axis d) (convexHull ℝ ((U.image F : Finset _) : Set _))) :
    ∀ U ⊆ L, ∀ V ⊆ H, ∀ x ∈ L, x ∈ convexHull ℝ ((U∪V : Finset _) : Set _) →
      x ∈ above (signedAxis d b) (convexHull ℝ (U : Set _)) := by
  intro U uL V vH x xL h
  apply pull_band_prism b c U x
  apply rule U uL V vH x xL
  rw [←Finset.image_union, ←bandFrame_hull]
  exact ⟨x,h,rfl⟩

/-- Any clean hole found after intersecting with a convex slab stays clean. -/
theorem chart_clean_in_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S P A : Finset E} {D : Set E} (cv : Convex ℝ D) (hP : ∀ x, x ∈ P ↔ x ∈ S ∧ x ∈ D)
    (hole : CleanHole P A) : CleanHole S A := by
  have pS : P ⊆ S := fun x hx => ((hP x).mp hx).1
  have aD : (A : Set E) ⊆ D := fun x hx => ((hP x).mp (hole.1 hx)).2
  exact ⟨hole.1.trans pS,hole.2.1,fun x hx h => hole.2.2 x
    ((hP x).mpr ⟨hx,convexHull_min aD cv h⟩) h⟩

end
end ConvexHoles
