import AffineStats.Lower
import AffineStats.Monotonicity
import AffineStats.ProductBound
import AffineStats.RankLimit

open Filter Finset
open scoped Topology
namespace AffineStats

/-- The exact limiting product from the parallel-flat construction in §2.1. -/
theorem lambda_ge_product {d k j : ℕ} (hkd : k ≤ d) (hj : j ≤ 2^(d-k)) :
    (∏ i ∈ Ioc k d, (1 - (1/2:ℝ)^i)) ≤ lambda d (j*2^k) := by
  have h := (tendsto_lambdaFinite d (j*2^k)).comp (tendsto_add_atTop_nat d)
  apply le_of_tendsto_of_tendsto' (rank_probability_tendsto hkd) h
  intro m
  have bound := lambdaFinite_lower (n := m+d) hkd (by omega) hj
  simpa only [Nat.add_sub_cancel, Function.comp_apply] using bound

/-- Proposition 1.1, with an explicit absolute constant in the one-sided
error bound. This formulation also holds for even j and j=0. -/
theorem proposition_one_one {d k j : ℕ} (hkd : k ≤ d) (hs : j*2^k ≤ 2^d) :
    1 - (1 - (1/2:ℝ)^(d-k)) * (1/2:ℝ)^k - (1/2:ℝ)^(2*k)/2 ≤ lambda d (j*2^k) := by
  have hj : j ≤ 2^(d-k) := by
    have hh : j*2^k ≤ 2^(d-k)*2^k := by rwa [← pow_add, Nat.sub_add_cancel hkd]
    exact Nat.le_of_mul_le_mul_right hh (by positivity)
  have err := (abs_le.mp (dyadic_product_error hkd)).1
  exact le_trans (by linarith only [err]) (lambda_ge_product hkd hj)

/-- The simpler lower bound recorded in the abstract. -/
theorem lambda_ge_one_sub_dyadic {d k j : ℕ} (hkd : k ≤ d) (hj : j ≤ 2^(d-k)) :
    1 - (1/2:ℝ)^k ≤ lambda d (j*2^k) := by
  have e := (finite_product_remainder (Ioc k d) (fun i => (1/2:ℝ)^i)
    (fun i _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)).1
  rw [dyadic_sum_Ioc hkd] at e
  exact le_trans (by linarith [show 0 ≤ (1/2:ℝ)^d by positivity]) (lambda_ge_product hkd hj)

end AffineStats
