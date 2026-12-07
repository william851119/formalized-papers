import ConvexHoles.ChartHole.GridGlue
import ConvexHoles.ChartHole.GridData

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {L R : Finset (Space (d+1))}

/-- The lower prism estimate, specialized to the grid and gap of a fork. -/
def SplitData.LowerPrism (D : SplitData d L R) : Prop :=
  ∀ c : ℝ, ∀ U V : Finset (Space (d+1)),
    (∀ x ∈ U ∪ V, ∀ j : Fin d, x j.castSucc ∈ D.ranges j) →
    (∀ x ∈ U, c ≤ x (Fin.last d)) →
    (∀ x ∈ V, c+D.t ≤ x (Fin.last d)) →
    ∀ u : Space (d+1), (∀ j : Fin d, u j.castSucc ∈ D.ranges j) →
    u (Fin.last d) ≤ c+D.H → u ∈ convexHull ℝ ((U : Set _) ∪ (V : Set _)) →
    u ∈ above (axis d) (convexHull ℝ (U : Set _))

theorem SplitData.clean_of_lowerPrism (D : SplitData d L R) (prism : D.LowerPrism)
    {A B : Finset (Space d)} (dis : Disjoint L R)
    (low : CleanHole (L.image (dropHeight d)) A)
    (high : CleanHole (R.image (dropHeight d)) B) :
    ∃ C : Finset (Space (d+1)), C.card=A.card+B.card ∧ CleanHole (L∪R) C := by
  apply glue_clean_holes dis low high
  · intro U uL V vR x xl inside
    exact prism D.c U V (fun q h => D.coord q (Finset.union_subset_union uL vR h))
      (fun q h => (D.lower q (uL h)).1) (fun q h => (D.upper q (vR h)).1)
      x (D.coord x (mem_union_left R xl)) (D.lower x xl).2 (by simpa only [coe_union] using inside)
  · let F := bandFrame d (-1) 0
    let c := -D.c-D.t-D.H
    have reflect : ∀ V ⊆ R, ∀ U ⊆ L, ∀ x ∈ R, x ∈ convexHull ℝ ((V∪U : Finset _) : Set _) →
        x ∈ above (-(axis d)) (convexHull ℝ (V : Set _)) := by
      apply chart_normalized_prism false 0 R L
      intro V vR U uL x xr
      change F x ∈ convexHull ℝ ((V.image F ∪ U.image F : Finset _) : Set _) → _
      intro mix
      have rg : ∀ q ∈ V.image F ∪ U.image F, ∀ j : Fin d, q j.castSucc ∈ D.ranges j := by
        intro q h j
        rw [←Finset.image_union] at h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        have gp : p∈L∪R := (mem_union.mp hp).elim (fun h => mem_union_right _ (vR h))
          (fun h => mem_union_left _ (uL h))
        simpa only [F,bandFrame_first] using D.coord p gp j
      have lo : ∀ q ∈ V.image F, c ≤ q (Fin.last d) := by
        intro q h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        simp [F,c]
        linarith [(D.upper p (vR hp)).2]
      have hi : ∀ q ∈ U.image F, c+D.t ≤ q (Fin.last d) := by
        intro q h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        simp [F,c]
        linarith [(D.lower p (uL hp)).2]
      have gridx (j : Fin d) : (F x) j.castSucc ∈ D.ranges j := by
        simpa only [F,bandFrame_first] using D.coord x (mem_union_right L xr) j
      have ceil : F x (Fin.last d) ≤ c+D.H := by
        simp [F,c]
        linarith [(D.upper x xr).1]
      exact prism c (V.image F) (U.image F) rg lo hi (F x) gridx ceil
        (by simpa only [coe_union] using mix)
    intro U uL V vR x xr h
    exact reflect V vR U uL x xr (by rwa [Finset.union_comm])

end
end ConvexHoles
