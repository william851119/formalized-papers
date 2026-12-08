import GraphPolyNormal.RootInequality
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace GraphPolyNormal
open Polynomial Finset Filter Asymptotics
noncomputable section

/-- Listing the root multiset preserves repetitions. -/
def rootRow (P : ℝ[X]) (i : Fin P.roots.toList.length) : ℝ := -P.roots.toList[i.val]

theorem real_factorization {P : ℝ[X]} (split : P.Splits) :
    P=C P.leadingCoeff*∏i,(X+C (rootRow P i)) := by
  rw [split.eq_prod_roots] at ⊢
  conv_rhs => rw [←split.eq_prod_roots]
  congr 1
  change (P.roots.map _).prod=∏i : Fin P.roots.toList.length,(X+C (-P.roots.toList[i.val]))
  simp only [map_neg,←sub_eq_add_neg]
  rw [Fin.prod_univ_fun_getElem P.roots.toList (fun t:ℝ=>X-C t)]
  rw [←Multiset.coe_toList P.roots] at ⊢
  simp

theorem nonneg_rootRow {P : ℝ[X]} (ne : P≠0) (coeff : ∀k,0≤P.coeff k) (i : Fin P.roots.toList.length) :
    0≤rootRow P i := by
  let x := P.roots.toList[i.val]
  have root : P.IsRoot x := (mem_roots ne).mp ((Multiset.mem_toList ..).mp (List.getElem_mem ..))
  change 0≤ -x
  by_contra! pos
  have xp : 0<x := by linarith
  have lc : 0<P.leadingCoeff := lt_of_le_of_ne (coeff P.natDegree) (leadingCoeff_ne_zero.mpr ne).symm
  have good : 0<P.eval x := by
    rw [eval_eq_sum_range]
    apply Finset.sum_pos'
    · exact fun k _=>mul_nonneg (coeff k) (pow_nonneg xp.le _)
    · exact ⟨_,mem_range.mpr (Nat.lt_succ_self _),mul_pos lc (pow_pos xp _)⟩
  exact good.ne' root

def positiveFactors {d : ℕ} (r : Fin d→ℝ) := univ.filter (fun i=>r i≠0)

theorem factor_next {d : ℕ} (r : Fin d→ℝ) :
    (∏i,(X+C (r i) : ℝ[X])).nextCoeff=∑i,r i := by
  simpa only [map_neg,sub_neg_eq_add,sum_neg_distrib,neg_neg] using
    (prod_X_sub_C_nextCoeff (s:=univ) (fun i=> -r i))

theorem factor_split {d : ℕ} (r : Fin d→ℝ) :
    (∏i,(X+C (r i) : ℝ[X]))=(∏i∈positiveFactors r,(X+C (r i) : ℝ[X]))*X^(d-(positiveFactors r).card) := by
  let A := positiveFactors r
  have sub : A⊆univ := subset_univ _
  rw [←prod_sdiff sub, mul_comm]
  congr 1
  calc
    _ = ∏_i ∈ univ\A,(X : ℝ[X]) := by
      apply prod_congr rfl
      intro i hi
      have zero : r i=0 := by simpa [A,positiveFactors] using (mem_sdiff.mp hi).2
      simp [zero]
    _ = _ := by simp [card_sdiff_of_subset sub,A]

theorem factor_nonzero_product {d : ℕ} (r : Fin d→ℝ) :
    (∏i,(X+C (r i):ℝ[X])).coeff (d-(positiveFactors r).card)=∏i∈positiveFactors r,r i := by
  rw [factor_split]
  let z := d-(positiveFactors r).card
  have step := coeff_mul_X_pow (∏i∈positiveFactors r,(X+C (r i):ℝ[X])) z 0
  simpa only [zero_add,coeff_zero_prod,coeff_add,coeff_X_zero,coeff_C_zero] using step

theorem factor_count {d : ℕ} (r : Fin d→ℝ) :
    let P := (∏i,(X+C (r i):ℝ[X]))
    P.natDegree-P.rootMultiplicity 0=(positiveFactors r).card := by
  intro P
  let A := positiveFactors r
  let Q := ∏i∈A,(X+C (r i):ℝ[X])
  have q : Q.coeff 0≠0 := by
    simp only [Q,coeff_zero_prod,coeff_X_zero,coeff_add,coeff_C_zero,zero_add]
    exact prod_ne_zero_iff.mpr (fun i hi=>(mem_filter.mp hi).2)
  have ne : Q≠0 := fun zero=>q (by simp [zero])
  have tr : Q.natTrailingDegree=0 := Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero q)
  have deg : P.natDegree=d := by
    change (∏i,(X+C (r i):ℝ[X])).natDegree=d
    rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_add_C _)]
    simp
  have rem : P.rootMultiplicity 0=d-A.card := by
    rw [rootMultiplicity_eq_natTrailingDegree']
    change (∏i,(X+C (r i):ℝ[X])).natTrailingDegree=_
    rw [factor_split]
    exact (natTrailingDegree_mul_X_pow ne _).trans (by rw [tr,zero_add])
  have ad : A.card≤d := A.card_le_univ.trans_eq (Fintype.card_fin d)
  rw [deg,rem]
  change d-(d-A.card)=A.card
  omega

/-- The variance of reflected Bernoulli probabilities is unchanged. -/
theorem reciprocal_variance (z : ℝ) (pos : 0<z) : z⁻¹/(1+z⁻¹)^2=z/(1+z)^2 := by
  field_simp
  ring

end
end GraphPolyNormal
