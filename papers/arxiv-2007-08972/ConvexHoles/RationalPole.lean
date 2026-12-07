import ConvexHoles.TowerPole
import Mathlib.NumberTheory.FunctionField
import Mathlib.Tactic.FinCases

namespace ConvexHoles.Tower
open Polynomial FunctionField WithZero
open scoped WithZero Classical
noncomputable section

/-- Every integral function is congruent to 0 or 1 at a rational binary place. -/
def BinaryResidues {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) : Prop :=
  ∀ a : K, v a≤1 → v a<1 ∨ v (a-1)<1

theorem rational_infinity_binary : BinaryResidues (RatFunc.inftyValuation (ZMod 2)) := by
  intro a integral
  rcases lt_or_eq_of_le integral with small|equal
  · exact Or.inl small
  right
  have nonzero : a≠0 := by intro e; simp [e] at equal
  have numerator := a.num_ne_zero nonzero
  have degree : a.num.natDegree=a.denom.natDegree := by
    rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuationDef,if_neg nonzero,←exp_zero (M:=ℤ),exp_inj] at equal
    unfold RatFunc.intDegree at equal
    omega
  have top : ∀ s : ZMod 2, s≠0 → s=1 := by decide
  have smaller := Polynomial.degree_sub_lt
    (by rw [degree_eq_natDegree numerator,degree_eq_natDegree a.denom_ne_zero,degree])
    numerator ((top _ (leadingCoeff_ne_zero.mpr numerator)).trans a.monic_denom.leadingCoeff.symm)
  let A := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))
  have denom : A a.denom ≠ 0 := by simpa [A] using a.denom_ne_zero
  have subtraction : a-1 = A (a.num-a.denom)/A a.denom := by
    rw [map_sub,sub_div,div_self denom]
    exact congrArg (·-1) a.num_div_denom.symm
  rw [subtraction,map_div₀]
  by_cases zero : a.num-a.denom=0
  · simp [zero]
  have dlt := (natDegree_lt_natDegree_iff zero).mpr smaller
  rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation.polynomial _ zero,
    RatFunc.inftyValuation_apply,RatFunc.inftyValuation.polynomial _ a.denom_ne_zero,←exp_sub,
    ←exp_zero (M:=ℤ),exp_lt_exp]
  omega

private theorem sum_two_of_dim {M : Type} [AddCommMonoid M] {n : ℕ} (two : n=2)
    (f : Fin n → M) : ∑ i, f i = f ⟨0,by omega⟩ + f ⟨1,by omega⟩ := by
  subst n
  exact Fin.sum_univ_two f

theorem pair_coordinates {K : Type} [Field K] (x : K) [Fact (Irreducible (stepPolynomial x))]
    (u : AdjoinRoot (stepPolynomial x)) : ∃ a b : K,
      u=AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root (stepPolynomial x) := by
  have nonzero := (Fact.out : Irreducible (stepPolynomial x)).ne_zero
  let B := AdjoinRoot.powerBasis nonzero
  have dim : B.dim=2 := (AdjoinRoot.powerBasis_dim nonzero).trans (stepPolynomial_degree x)
  have sum := B.basis.sum_repr u
  rw [sum_two_of_dim dim] at sum
  refine ⟨B.basis.repr u ⟨0,by omega⟩,B.basis.repr u ⟨1,by omega⟩,?_⟩
  simp only [B.basis_eq_pow,Fin.val_mk,pow_zero,pow_one,Algebra.smul_def,mul_one] at sum
  exact sum.symm

theorem next_infinity_binary {K : Type} [Field K] [CharP K 2] (v : Valuation K ℤᵐ⁰) {x : K}
    (simple : v x=exp (1:ℤ)) [Fact (Irreducible (stepPolynomial x))]
    (binary : BinaryResidues v) : BinaryResidues (nextPole v simple) := by
  intro u regular
  obtain ⟨a,b,rfl⟩ := pair_coordinates x u
  rw [nextPole_pair] at regular
  obtain ⟨ha,hb⟩ := max_le_iff.mp regular
  have va : v a≤1 := by
    by_contra! gt
    exact ha.not_gt (one_lt_pow₀ gt (by decide))
  have odd : exp (3:ℤ)*(v b)^2<1 := by
    by_cases bz : b=0
    · simp [bz]
    have nv := (v.ne_zero_iff).mpr bz
    rw [←exp_log nv,←exp_nsmul,←exp_add,←exp_zero (M:=ℤ),exp_le_exp] at hb
    rw [←exp_log nv,←exp_nsmul,←exp_add,←exp_zero (M:=ℤ),exp_lt_exp]
    simp only [nsmul_eq_mul] at *
    omega
  have bound {t : K} (h : v t<1) :
      nextPole v simple (AdjoinRoot.of _ t+AdjoinRoot.of _ b*AdjoinRoot.root _)<1 := by
    rw [nextPole_pair]
    exact max_lt (pow_lt_one₀ zero_le' h (by decide)) odd
  rcases binary a va with h|h
  · exact Or.inl (bound h)
  · right
    have eq : AdjoinRoot.of (stepPolynomial x) a + AdjoinRoot.of _ b * AdjoinRoot.root _ - 1 =
        AdjoinRoot.of _ (a-1) + AdjoinRoot.of _ b * AdjoinRoot.root _ := by rw [map_sub,map_one]; ring
    rw [eq]
    exact bound h

end
end ConvexHoles.Tower
