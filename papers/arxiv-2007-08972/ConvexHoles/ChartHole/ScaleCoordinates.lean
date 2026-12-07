import ConvexHoles.HeightSchedule
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace ChartHole
open Set Finset Function Module
open scoped Classical
noncomputable section

/-- Among a separating finite family of linear coordinates, some subfamily
is a linear coordinate system. -/
theorem select_coordinates {n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (f : Fin n → Module.Dual ℝ W)
    (sep : ∀ w : W, (∀ j, f j w = 0) → w = 0) :
    ∃ (J : Type) (_ : Fintype J) (j : J → Fin n), Injective j ∧
      ∃ e : W ≃ₗ[ℝ] (J → ℝ), ∀ w i, e w i = f (j i) w := by
  obtain ⟨J, j, ji, sp, li⟩ := exists_linearIndependent' ℝ f
  letI : Fintype J := Fintype.ofInjective j ji
  let F : W →ₗ[ℝ] (J → ℝ) := LinearMap.pi (f ∘ j)
  have inj : Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    apply sep
    let Z := LinearMap.ker (Module.Dual.eval ℝ W w)
    have ss : Submodule.span ℝ (Set.range (f ∘ j)) ≤ Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact congrFun hw i
    rw [sp] at ss
    exact fun i => ss (Submodule.subset_span (mem_range_self i))
  have le₁ := LinearMap.finrank_le_finrank_of_injective inj
  have le₂ := li.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq] at le₂
  have eq : finrank ℝ W = finrank ℝ (J → ℝ) := le_antisymm le₁ (by simpa using le₂)
  exact ⟨J, inferInstance, j, ji, LinearMap.linearEquivOfInjective F inj eq, fun _ _ => rfl⟩

def massMap (ι : Type) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

@[simp] theorem massMap_apply {ι : Type} [Fintype ι] (x : ι → ℝ) : massMap ι x = ∑ i, x i := by
  simp [massMap]

/-- Coordinate axes that parameterize the affine simplex through its
zero-sum variations of barycentric weights. -/
theorem simplex_coordinates {d : ℕ} {ι : Type} [Fintype ι] (v : ι → ConvexHoles.Space d)
    (ind : AffineIndependent ℝ v) :
    ∃ (J : Type) (_ : Fintype J) (j : J → Fin d), Injective j ∧
      ∃ e : (massMap ι).ker ≃ₗ[ℝ] (J → ℝ), ∀ w k, e w k = ∑ i, w.val i * v i (j k) := by
  let W := (massMap ι).ker
  let row (k : Fin d) : Module.Dual ℝ W :=
    (∑ i, (v i k) • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).comp W.subtype
  have form (k : Fin d) (w : W) : row k w = ∑ i, w.val i * v i k := by
    simp [row, mul_comm]
  have sep (w : W) (h : ∀ k, row k w = 0) : w = 0 := by
    have hm : ∑ i, w.val i = 0 := by rw [← massMap_apply]; exact w.property
    have hv : ∑ i, w.val i • v i = 0 := by
      ext k
      simpa [form, WithLp.ofLp_sum, Finset.sum_apply] using h k
    ext i
    exact ind.eq_zero_of_sum_eq_zero hm hv i (mem_univ _)
  obtain ⟨J,F,j,ji,e,ef⟩ := select_coordinates row sep
  exact ⟨J,F,j,ji,e,fun w k => (ef w k).trans (form _ _)⟩

end
end ChartHole
