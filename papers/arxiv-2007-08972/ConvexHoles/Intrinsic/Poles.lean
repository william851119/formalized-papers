import ConvexHoles.RiemannJets
import RiemannRoch.CoordinateFree.RiemannRoch
namespace ConvexHoles
open FunctionField Module
open scoped Polynomial RatFunc WithZero
noncomputable section

variable {K : Type*} [Field K] [Algebra BitField K]
  [Algebra BitField[X] K] [Algebra BitField⟮X⟯ K]
  [IsScalarTower BitField BitField[X] K] [IsScalarTower BitField[X] BitField⟮X⟯ K]
  [FunctionField BitField K] [Algebra.IsSeparable BitField⟮X⟯ K]

/-- Every function has only finitely many poles; its nonnegative polar divisor
controls its intrinsic normalized valuation at every place. -/
theorem intrinsic_finite_poles (f : K) :
    ∃ D : FunctionField.Divisor BitField K,0≤D ∧ f∈divisorSpace (fun p : Place BitField K => p.valuation) D := by
  classical
  by_cases hf : f=0
  · exact ⟨0,le_rfl,hf ▸ Submodule.zero_mem _⟩
  let u := Additive.ofMul (Units.mk0 f hf)
  let D := FunctionField.principalDivisor BitField K u
  refine ⟨(-D)⊔0,le_sup_right,?_⟩
  intro p
  obtain ⟨w,rfl⟩ := (chartToPlace BitField K).surjective p
  have hv := Chart.placeValuation_eq_exp_neg_principalDivisor BitField K u w
  change Chart.placeValuation BitField K w f=WithZero.exp (-(Chart.principalDivisorA BitField K u w)) at hv
  change ((chartToPlace BitField K) w).valuation f ≤ _
  rw [placeValuation_eq,hv]
  apply WithZero.exp_le_exp.mpr
  have eq : D (chartToPlace BitField K w)=Chart.principalDivisorA BitField K u w := by
    change (Chart.principalDivisorA BitField K u) ((chartToPlace BitField K).symm ((chartToPlace BitField K) w)) = _
    rw [Equiv.symm_apply_apply]
  rw [←eq]
  exact (show -D≤(-D)⊔0 from le_sup_left) _

theorem rational_intrinsic_genus : FunctionField.genus BitField (RatFunc BitField)=0 := by
  rw [FunctionField.genus_eq_genusChart]
  exact FunctionField.Chart.genus_ratFunc BitField

end
end ConvexHoles
