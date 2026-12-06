import Nikodym.StandardCount
import Nikodym.HilbertAsymptotics

namespace Nikodym

open Polynomial

private theorem degree_le_of_dominated (P Q : Polynomial ℚ)
    (pos : ∃ N : ℕ, ∀ k ≥ N, 0 ≤ P.eval (k:ℚ))
    (le : ∃ N : ℕ, ∀ k ≥ N, P.eval (k:ℚ) ≤ Q.eval (k:ℚ)) : P.natDegree ≤ Q.natDegree := by
  by_contra! h
  obtain ⟨N,hle⟩ := le
  have neg := leadingCoeff_nonneg_of_nat_tail (Q-P) ⟨N,fun k hk ↦ by
    simpa only [eval_sub,sub_nonneg] using hle k hk⟩
  rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by exact h))] at neg
  have pn : P ≠ 0 := by intro hz; simp [hz] at h
  exact (not_le_of_gt (leadingCoeff_pos_of_nat_tail P pn pos)) (by linarith)

/-- The degree of the actual affine Hilbert polynomial equals the transcendence
degree of the affine coordinate domain. -/
theorem hilbert_polynomial_degree_eq_trdeg {E : Type*} [Field E] {d : ℕ}
    (I : Ideal (GridPolynomial E d)) [I.IsPrime] (r : ℕ)
    (dimension : Algebra.trdeg E (GridPolynomial E d ⧸ I) = r) :
    (affineHilbertPolynomial I).natDegree = r := by
  let H := affineHilbertPolynomial I
  obtain ⟨N,agree⟩ := affineHilbertPolynomial_eventual I
  obtain ⟨C,bound⟩ := hilbert_growth_upper I r dimension
  have positive : ∃ N : ℕ, ∀ k ≥ N, 0 ≤ H.eval (k:ℚ) :=
    ⟨N,fun k hk ↦ (agree k hk).symm ▸ Nat.cast_nonneg _⟩
  apply le_antisymm
  · let Q := Polynomial.C (C:ℚ)*(X+1)^r
    have le : H.natDegree ≤ Q.natDegree := by
      apply degree_le_of_dominated _ _ positive
      refine ⟨N,fun k hk ↦ ?_⟩
      simp only [Q,H,agree k hk,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
      exact_mod_cast bound k
    apply le.trans
    calc
      Q.natDegree ≤ (Polynomial.C (C:ℚ)).natDegree + ((X+1)^r : Polynomial ℚ).natDegree :=
        natDegree_mul_le
      _ = r := by
        rw [natDegree_C,zero_add,natDegree_pow,
          show ((X+1 : Polynomial ℚ)).natDegree = 1 from natDegree_X_add_C 1,Nat.mul_one]
  · let Q := preHilbertPoly ℚ r 0
    rw [← natDegree_preHilbertPoly ℚ r 0]
    apply degree_le_of_dominated Q H
    · refine ⟨0,fun k _ ↦ ?_⟩
      rw [show Q = preHilbertPoly ℚ r 0 from rfl, preHilbertPoly_eq_choose_sub_add _ _ (Nat.zero_le k)]
      positivity
    · refine ⟨N,fun k hk ↦ ?_⟩
      rw [show Q = preHilbertPoly ℚ r 0 from rfl, preHilbertPoly_eq_choose_sub_add _ _ (Nat.zero_le k),
        show H = affineHilbertPolynomial I from rfl, agree k hk, Nat.sub_zero]
      exact_mod_cast hilbert_growth_lower I r dimension.ge k

end Nikodym
