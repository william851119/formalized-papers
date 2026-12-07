import AlmostNets.Sampling
import Mathlib.Algebra.Polynomial.Coeff

namespace AlmostNets
open Finset Polynomial
open scoped Classical
noncomputable section

/-- The probability mass function of the hit count on independent uniform
samples, in integer counts before division by the size of the sample space. -/
theorem binomial_hit_count {X : Type*} [Fintype X] (A : Finset X) (T k : ℕ) :
    (univ.filter (fun z : Fin T → X ↦ hits A z=k)).card =
      (T.choose k)*A.card^k*Aᶜ.card^(T-k) := by
  let w (x : X) : Polynomial ℕ := if x∈A then Polynomial.X else 1
  have product (z : Fin T → X) : Polynomial.X^(hits A z)=∏ i,w (z i) := by simp [hits,w,prod_ite]
  have sumW : ∑ x,w x=C (A.card)*Polynomial.X+C (Aᶜ.card) := by
    simp [w,sum_ite,nsmul_eq_mul,filter_not,Finset.compl_eq_univ_sdiff]
  have gf : ∑ z : Fin T → X, Polynomial.X^(hits A z)=(C A.card*Polynomial.X+C Aᶜ.card)^T := by
    simp_rw [product]
    rw [←Fintype.prod_sum]
    simp [sumW]
  have term (j : ℕ) : (C A.card*Polynomial.X)^j*(C Aᶜ.card)^(T-j)*(T.choose j:Polynomial ℕ) =
      C ((T.choose j)*A.card^j*Aᶜ.card^(T-j))*Polynomial.X^j := by
    simp [mul_pow]
    ring
  have coef := congrArg (fun f : Polynomial ℕ ↦ f.coeff k) gf
  simp only [add_pow,term,finset_sum_coeff,coeff_X_pow,coeff_C_mul_X_pow] at coef
  by_cases hk : k≤T
  · simpa [Nat.lt_succ_iff,hk,eq_comm] using coef
  · simpa [Nat.lt_succ_iff,hk,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk),eq_comm] using coef

end
end AlmostNets
