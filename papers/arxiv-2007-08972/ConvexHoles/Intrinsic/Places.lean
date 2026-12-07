import ConvexHoles.RiemannJets
import RiemannRoch.CoordinateFree.RiemannRoch
namespace ConvexHoles
open FunctionField WithZero
open scoped WithZero
noncomputable section

variable {K : Type*} [Field K] [Algebra BitField K]

private theorem nontrivial_of_onto (v : Valuation K ℤᵐ⁰) (onto : Function.Surjective v) :
    v.IsNontrivial := by
  obtain ⟨x,hx⟩ := onto (exp (-1:ℤ))
  exact ⟨x,by rw [hx]; simp,by rw [hx,←exp_zero (M:=ℤ),ne_eq,exp_inj]; decide⟩

private def binaryNormalization (v : Valuation K ℤᵐ⁰) (onto : Function.Surjective v) :
    MonoidWithZeroHom.ValueGroup₀ (.ofClass v.valuationSubring.valuation) ≃*o ℤᵐ⁰ := by
  letI := nontrivial_of_onto v onto
  exact (Valuation.isEquiv_valuation_valuationSubring v).orderMonoidIso.symm.trans
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)

/-- An onto integer valuation determines an intrinsic function-field place
without changing its valuation ring or its normalization. -/
def intrinsicPlace (v : Valuation K ℤᵐ⁰) (onto : Function.Surjective v) : Place BitField K where
  toValuationSubring := v.valuationSubring
  ne_top := fun h => (Valuation.valuationSubring_eq_top_iff v).mp h (nontrivial_of_onto v onto)
  triv_on_k c := by
    fin_cases c
    · simp
    · simp
  isDiscrete := ⟨binaryNormalization v onto⟩

theorem intrinsicPlace_valuation (v : Valuation K ℤᵐ⁰) (onto : Function.Surjective v) :
    (intrinsicPlace v onto).valuation = v := by
  letI := nontrivial_of_onto v onto
  let e := Valuation.isEquiv_valuation_valuationSubring v
  have n := FunctionField.orderMonoidIso_withZeroMulInt_unique (intrinsicPlace v onto).normalization (binaryNormalization v onto)
  ext x
  change (intrinsicPlace v onto).normalization (v.valuationSubring.valuation.restrict x)=v x
  rw [n]
  change (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)
    (e.orderMonoidIso.symm (v.valuationSubring.valuation.restrict x))=v x
  rw [show e.orderMonoidIso.symm (v.valuationSubring.valuation.restrict x)=v.restrict x from
    e.orderMonoidIso.symm_apply_eq.mpr (e.orderMonoidIso_spec x).symm]
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective onto x

end
end ConvexHoles
