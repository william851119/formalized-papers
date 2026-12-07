import AlmostNets.Sampling

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

/-- Numerical budget for at most q^(8dt) type/filter tests, including
the factor two for the two one-sided tail probabilities. -/
theorem sampling_budget {q K M : ℕ} (hq : 2≤q) (hK : 4≤K) (tests : M≤q^(8*K))
    {ε m : ℝ} (ep : 0<ε) (small : ε≤1/2) (size : 33*(K:ℝ)*Real.log q≤m*ε^2) :
    (2*(M:ℝ))*Real.exp (-(ε^2/2-ε^3/2)*m)≤1 ∧
    (2*(M:ℝ))*Real.exp (-(ε^2/2)*m)≤1 := by
  have qp : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have log2 : Real.log 2≤Real.log (q:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have lp : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤q))
  have kp : (4:ℝ)≤K := by exact_mod_cast hK
  have mp : 0≤m := by
    by_contra! neg
    have := mul_neg_of_neg_of_pos neg (sq_pos_of_pos ep)
    nlinarith only [size,this,mul_nonneg (Nat.cast_nonneg K) lp]
  have count : (M:ℝ)≤Real.exp ((8*(K:ℝ))*Real.log q) := by
    rw [show (8:ℝ)*K=((8*K:ℕ):ℝ) by push_cast; rfl,Real.exp_nat_mul,Real.exp_log qp]
    exact_mod_cast tests
  have compare : 2*(M:ℝ) ≤ Real.exp (Real.log 2 + (8*(K:ℝ))*Real.log q) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith
  have threshold : Real.log 2+(8*(K:ℝ))*Real.log q ≤ ε^2*m/4 := by
    nlinarith only [size,log2,mul_nonneg (sub_nonneg.mpr kp) lp]
  have upper : ε^2*m/4≤(ε^2/2-ε^3/2)*m := by
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr small)) mp]
  have base (c : ℝ) (hc : ε^2*m/4≤c) : 2*(M:ℝ)*Real.exp (-c)≤1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact compare.trans (Real.exp_le_exp.mpr (threshold.trans hc))
  constructor
  · simpa only [neg_mul] using base _ upper
  · have le : ε^2*m/4 ≤ (ε^2/2)*m := by nlinarith only [mul_nonneg (sq_nonneg ε) mp]
    simpa only [neg_mul] using base _ le

theorem exists_balanced_sample {J X : Type*} [Fintype J] [Fintype X] [Nonempty X]
    {T q K : ℕ} (hq : 2≤q) (hK : 4≤K) (tests : Fintype.card J≤q^(8*K)) (A : J → Finset X)
    {ε m : ℝ} (ep : 0<ε) (small : ε≤1/2) (mp : 0<m) (size : 33*(K:ℝ)*Real.log q≤m*ε^2)
    (mean : ∀ j,(T:ℝ)*(A j).card/(Fintype.card X:ℝ)=m) :
    ∃ z : Fin T → X, ∀ j, (1-ε)*m ≤ (hits (A j) z:ℝ) ∧ (hits (A j) z:ℝ)≤(1+ε)*m := by
  have caps := sampling_budget hq hK tests ep small size
  exact simultaneous_samples A ep mp mean caps.1 caps.2

end
end AlmostNets
