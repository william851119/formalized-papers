import ConvexHoles.ChartHole.ScaleCoordinates

namespace ChartHole
open ConvexHoles Set Finset Function
open scoped Classical
noncomputable section

def evCoord {d : ℕ} (j : Fin d) : Space d →ₗ[ℝ] ℝ :=
  { toFun := fun x => x j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] theorem evCoord_apply {d : ℕ} (j : Fin d) (p : Space d) : evCoord j p = p j := rfl

structure SimplexFrame {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Space d) where
  axes : Set (Fin d)
  weights : Space d →ᵃ[ℝ] (ι → ℝ)
  depends : ∀ p q : Space d, (∀ j ∈ axes, p j = q j) → weights p = weights q
  atVertex : ∀ i, weights (v i) = Pi.single i 1
  mass : ∀ p, ∑ i, weights p i = 1
  reconstruct : ∀ p, ∀ j ∈ axes, ∑ i, weights p i * v i j = p j

theorem simplexFrame_exists {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → Space d) (ind : AffineIndependent ℝ v) (w : ι → ℝ) (ws : ∑ i, w i = 1)
    (p : Space d) (bar : ∑ i, w i • v i = p) :
    ∃ F : SimplexFrame v, F.weights p = w := by
  obtain ⟨J, inst, j, _, e, ef⟩ := simplex_coordinates v ind
  letI : Fintype J := inst
  let r : Space d →ₗ[ℝ] (J → ℝ) := LinearMap.pi (fun k => evCoord (j k))
  let L := (massMap ι).ker.subtype.comp (e.symm.toLinearMap.comp r)
  let f := L.toAffineMap + AffineMap.const ℝ (Space d) (w - L p)
  have form (x : Space d) : f x = w + (e.symm (r x - r p)).val := by
    change L x + (w - L p) = _
    rw [map_sub]
    change L x + (w - L p) = w + (L x - L p)
    abel
  have barc (k : Fin d) : ∑ i, w i * v i k = p k := by
    simpa using congrArg (evCoord k) bar
  have vm (x : Space d) : ∑ i, f x i = 1 := by
    let u := e.symm (r x - r p)
    have z : ∑ i, u.val i = 0 := by rw [← massMap_apply]; exact u.property
    rw [form]
    change (∑ i, (w i + u.val i)) = 1
    rw [Finset.sum_add_distrib, ws, z, add_zero]
  refine ⟨⟨range j, f, ?_, ?_, vm, ?_⟩, by simp [form]⟩
  · intro a b same
    have eq : r a = r b := funext (fun k => same (j k) (mem_range_self _))
    rw [form, form, eq]
  · intro i
    let δ : (massMap ι).ker := ⟨Pi.single i 1 - w, by
      rw [LinearMap.mem_ker, massMap_apply]
      simp [Finset.sum_sub_distrib, ws]⟩
    have h : e δ = r (v i) - r p := by
      ext k
      rw [ef]
      change (∑ l, ((Pi.single i (1 : ℝ) : ι → ℝ) l - w l) * v l (j k)) = v i (j k) - p (j k)
      simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, barc]
    rw [form, ← h, e.symm_apply_apply]
    change w + (Pi.single i 1 - w) = _
    abel
  · intro x k hk
    obtain ⟨l, rfl⟩ := hk
    let u := e.symm (r x - r p)
    have h := ef u l
    rw [show e u = r x - r p from e.apply_symm_apply _] at h
    change x (j l) - p (j l) = _ at h
    rw [form]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [barc, ← h]
    ring

end
end ChartHole
