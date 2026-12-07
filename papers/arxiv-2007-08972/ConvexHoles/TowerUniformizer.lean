import ConvexHoles.TowerGenerators
import ConvexHoles.TowerExpansion
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Valuation.Discrete.Basic

namespace ConvexHoles.Tower
open PowerSeries WithZero
open scoped WithZero
noncomputable section

variable {K : Type} [Field K]

theorem valuation_onto {v : Valuation K ℤᵐ⁰} {u : K} (uniform : v u=exp (-1:ℤ)) :
    Function.Surjective v := by
  intro y
  by_cases zero : y=0
  · exact ⟨0,by simp [zero]⟩
  refine ⟨u^(-WithZero.log y),?_⟩
  rw [map_zpow₀,uniform,←exp_zsmul,Int.zsmul_eq_mul,neg_mul_neg,mul_one,exp_log zero]

theorem dvr_of_onto {v : Valuation K ℤᵐ⁰} (onto : Function.Surjective v) :
    IsDiscreteValuationRing v.valuationSubring := by
  obtain ⟨u,hu⟩ := onto (exp (-1:ℤ))
  haveI : v.IsNontrivial := ⟨u,by rw [hu]; simp,by rw [hu,←exp_zero (M:=ℤ),ne_eq,exp_inj]; decide⟩
  infer_instance

/-- x₁⁴−x₁ is a uniformizer simultaneously at every branch over a nonzero
element of F₄. Its expansion is T⁴−T. -/
theorem Generators.uniformizer {k : ℕ} {x : K} {E : SplitEvaluations k x}
    (G : Generators E) (b : Branch k) :
    discreteAt (E.atBranch b) (G.first^4-G.first)=exp (-1:ℤ) := by
  let T := (X : Series)
  let a := (b.1 : Constants)
  let f := E.atBranch b
  have seriesChar : CharP Series 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R:=Constants)) 2
  letI := seriesChar
  have fourth (s t : Series) : (s+t)^4=s^4+t^4 := by
    exact add_pow_expChar_pow s t 2 2
  have fixed : a^4=a := by
    letI : Fintype Constants := Fintype.ofFinite _
    simpa [card_constants] using FiniteField.pow_card a
  have eval : f (G.first^4-G.first)=algebraMap Series (FractionRing Series) (T^4-T) := by
    rw [map_sub,map_pow,G.first_series,←map_pow,←map_sub]
    apply congrArg
    rw [fourth,←map_pow,fixed]
    ring
  change Valued.v (laurentEquiv (f _))=_
  rw [eval,laurentEquiv.commutes,map_sub,map_pow,sub_eq_add_neg]
  let T' := algebraMap Series (LaurentSeries Constants) T
  have one : Valued.v T' = exp (-1:ℤ) := by
    simpa [T',T] using LaurentSeries.valuation_X_pow Constants 1
  have four : Valued.v (T'^4) = exp (-4:ℤ) := by
    rw [map_pow,one,←exp_nsmul]
    rfl
  change Valued.v (T'^4 + -T')=_
  have lt : Valued.v (T'^4)<Valued.v (-T') := by rw [four,Valuation.map_neg,one,exp_lt_exp]; decide
  rw [Valuation.map_add_eq_of_lt_right _ lt,Valuation.map_neg,one]

end
end ConvexHoles.Tower
