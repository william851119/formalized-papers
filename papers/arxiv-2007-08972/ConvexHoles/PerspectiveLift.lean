import ConvexHoles.PerspectiveHull

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

variable {d : ℕ} (φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ))

/-- All points on the chosen side projecting to one of the specified vertices. -/
def rayVertices (V : Finset (Space (d+1))) (A : Finset (Space d)) :=
  (positiveSide φ V).filter fun x => perspective (φ x)∈A

@[simp] theorem mem_rayVertices {V : Finset (Space (d+1))} {A : Finset (Space d)} {x : Space (d+1)} :
    x∈rayVertices φ V A ↔ x∈V ∧ 0<(φ x).2 ∧ perspective (φ x)∈A := by
  simp [rayVertices,positiveSide,and_assoc]

private theorem hull_in_cone {B : Finset (Space (d+1))} {p : Space (d+1)}
    {C : Set (Space d)} (cv : Convex ℝ C) (pivot : φ p=0)
    (vertices : ∀ x∈B, x=p ∨ 0<(φ x).2 ∧ perspective (φ x)∈C) :
    convexHull ℝ (B:Set _) ⊆ φ ⁻¹' risingCone C := by
  apply convexHull_min _ ((risingCone_convex cv).affine_preimage φ.toAffineMap)
  intro x hx
  rcases vertices x hx with rfl|⟨h,mem⟩
  · exact Or.inl pivot
  · exact (mem_risingCone h).mpr mem

private theorem interior_projects {B : Finset (Space (d+1))} {C : Set (Space d)}
    (hull : convexHull ℝ (B:Set _)⊆φ ⁻¹' risingCone C) {x : Space (d+1)}
    (inside : x∈convInterior (B:Set _)) :
    0<(φ x).2 ∧ perspective (φ x)∈interior C := by
  let heightLine := fun t : ℝ => φ.symm ((φ x).1,t)
  have ct : Continuous heightLine := φ.symm.continuous_of_finiteDimensional.comp
    (continuous_const.prodMk continuous_id)
  have hsub : heightLine ⁻¹' convInterior (B:Set _) ⊆ Ici (0:ℝ) := by
    intro t ht
    have h := hull (interior_subset ht)
    change φ (φ.symm ((φ x).1,t)) ∈ risingCone C at h
    rw [φ.apply_symm_apply] at h
    rcases h with h|⟨u,_,r,hr,e⟩
    · have := congrArg Prod.snd h
      change t=0 at this
      exact this.ge
    · have := congrArg Prod.snd e
      change t=r at this
      exact this ▸ hr.le
  have hline : (φ x).2 ∈ heightLine ⁻¹' convInterior (B:Set _) := by simpa [heightLine] using inside
  have pos := interior_maximal hsub (isOpen_interior.preimage ct) hline
  rw [interior_Ici] at pos
  have hp : 0<(φ x).2 := pos
  let slice := fun u : Space d => φ.symm ((φ x).2 • u,(φ x).2)
  have cs : Continuous slice := φ.symm.continuous_of_finiteDimensional.comp
    ((continuous_const.smul continuous_id).prodMk continuous_const)
  have sub : slice ⁻¹' convInterior (B:Set _) ⊆ C := by
    intro y hy
    have h := hull (interior_subset hy)
    change φ (φ.symm ((φ x).2 • y,(φ x).2)) ∈ risingCone C at h
    rw [φ.apply_symm_apply] at h
    have z := (mem_risingCone (z:=((φ x).2 • y,(φ x).2)) hp).mp h
    simpa [perspective,smul_smul,hp.ne'] using z
  refine ⟨hp,interior_maximal sub (isOpen_interior.preimage cs) ?_⟩
  change φ.symm ((φ x).2 • perspective (φ x),(φ x).2) ∈ convInterior (B:Set _)
  simpa [perspective,smul_smul,hp.ne'] using inside

/-- A hole in the projected positive-side configuration lifts to a hole containing the pivot. -/
theorem lift_projected_hole {V : Finset (Space (d+1))} {A : Finset (Space d)}
    {p : Space (d+1)} (pv : p∈V) (pivot : φ p=0)
    (inj : Set.InjOn (perspective ∘ φ) (positiveSide φ V : Set _))
    (hole : IsHole ((positiveSide φ V).image (perspective ∘ φ)) A) :
    IsHole V (insert p (rayVertices φ V A)) := by
  let B := insert p (rayVertices φ V A)
  have pt (x : Space (d+1)) (hx : x∈B) :
      x=p ∨ x∈V ∧ 0<(φ x).2 ∧ perspective (φ x)∈A :=
    (mem_insert.mp hx).imp_right (fun z => (mem_rayVertices φ).mp z)
  have ex (x : Space (d+1)) (hx : x∈B) : x∈(convexHull ℝ (B:Set _)).extremePoints ℝ := by
    apply (extreme_iff_not_in_erase hx).mpr
    by_cases eq : x=p
    · subst x
      have sub : convexHull ℝ (B.erase p : Set _) ⊆
          φ ⁻¹' {z : Space d × ℝ | 0<z.2} := by
        apply convexHull_min _ (Convex.affine_preimage φ.toAffineMap
          (convex_halfSpace_gt (LinearMap.snd ℝ (Space d) ℝ).isLinear 0))
        intro y hy
        obtain ⟨ne,mem⟩ := mem_erase.mp hy
        exact ((pt y mem).resolve_left ne).2.1
      intro bad
      have := sub bad
      change 0 < (φ p).2 at this
      rw [pivot] at this
      exact lt_irrefl _ this
    · obtain ⟨xv,xp,xa⟩ := (pt x hx).resolve_left eq
      let a := perspective (φ x)
      have no := (extreme_iff_not_in_erase xa).mp (hole.2.1 a xa)
      have cone := hull_in_cone φ (B:=B.erase x) (C:=convexHull ℝ (A.erase a:Set _))
        (convex_convexHull ..) pivot (fun y hy => by
          obtain ⟨ne,yb⟩ := mem_erase.mp hy
          rcases pt y yb with rfl|⟨yv,yp,ya⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨yp,subset_convexHull ℝ _ (mem_erase.mpr ⟨?_,ya⟩)⟩
            exact fun same => ne (inj (mem_filter.mpr ⟨yv,yp⟩) (mem_filter.mpr ⟨xv,xp⟩) same))
      exact fun bad => no ((mem_risingCone xp).mp (cone bad))
  refine ⟨fun x hx => (pt x hx).elim (fun eq => eq ▸ pv) And.left,ex,Set.disjoint_left.mpr ?_⟩
  intro x xv inside
  have cone := hull_in_cone φ (B:=B) (C:=convexHull ℝ (A:Set _)) (convex_convexHull ..) pivot
    (fun y hy => (pt y hy).imp_right fun z => ⟨z.2.1,subset_convexHull ℝ _ z.2.2⟩)
  obtain ⟨pos,proj⟩ := interior_projects φ cone inside
  exact Set.disjoint_left.mp hole.2.2 (mem_image_of_mem (perspective ∘ φ) (mem_filter.mpr ⟨xv,pos⟩)) proj

end
end ConvexHoles
