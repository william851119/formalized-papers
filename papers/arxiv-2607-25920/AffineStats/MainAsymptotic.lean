import AffineStats.PropositionOne
import AffineStats.FiniteBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The half-dimension choice and uniform error estimates in the proof of Theorem 1.2. -/

open Filter Finset
open scoped Topology BigOperators

namespace AffineStats

private theorem shifted_dyadic_sum (k t : ℕ) (ht : t ≤ k) :
    (∑ i ∈ range t, (1/2:ℝ)^(k-(i+1))) =
      2*((1/2:ℝ)^(k-t) - (1/2:ℝ)^k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih (by omega)]
    have h : k - t = k - (t+1) + 1 := by omega
    rw [h, pow_succ]
    ring

/-- The product loss in the last paragraph of §3 with a = floor(k/2).
The estimate is uniform in every other parameter. -/
theorem half_k_product (k : ℕ) (hk : 4 ≤ k) :
    1 - 2*(1/2:ℝ)^(k/2) ≤ (1-(1/2:ℝ)^(k/2)) *
      ∏ i ∈ range (k/2-1), (1-(1/2:ℝ)^(k-(i+1))) := by
  let a := k/2
  have h := (finite_product_remainder (range (a-1)) (fun i => (1/2:ℝ)^(k-(i+1)))
    (fun i _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)).1
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hak : a ≤ k := by dsimp [a]; omega
  rw [shifted_dyadic_sum k (a-1) (by omega),
    show k-(a-1) = (k-a)+1 by omega, pow_succ] at h
  have hpow : (1/2:ℝ)^(k-a) ≤ (1/2:ℝ)^a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [a]; omega)
  let P := ∏ i ∈ range (a-1), (1-(1/2:ℝ)^(k-(i+1)))
  have hP : 1-(1/2:ℝ)^a ≤ P := by
    change _ ≤ ∏ i ∈ range (a-1), _
    linarith [show 0 ≤ (1/2:ℝ)^k by positivity]
  have small : (1/2:ℝ)^a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change _ ≤ (1-(1/2:ℝ)^a) * P
  nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr small), sq_nonneg ((1/2:ℝ)^a)]

theorem lambda_le_finite {d n : ℕ} (hd : d ≤ n) (s : ℕ) :
    lambda d s ≤ lambdaFinite n d s := by
  apply le_of_tendsto (tendsto_lambdaFinite d s)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact lambdaFinite_antitone hd hm

private theorem lower_first_order {d k j : ℕ} (hkd : k ≤ d) (hs : j*2^k ≤ 2^d) :
    1-(1-(1/2:ℝ)^(d-k))*(1/2:ℝ)^k ≤ lambda d (j*2^k) := by
  have mult : j*2^k ≤ 2^(d-k)*2^k := by rwa [← pow_add, Nat.sub_add_cancel hkd]
  have hj := Nat.le_of_mul_le_mul_right mult (by positivity)
  have h := (finite_product_remainder (Ioc k d) (fun i => (1/2:ℝ)^i)
    (fun i _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)).1
  rw [dyadic_sum_Ioc hkd] at h
  have split : (1/2:ℝ)^(d-k) * (1/2:ℝ)^k = (1/2:ℝ)^d := by rw [← pow_add, Nat.sub_add_cancel hkd]
  exact le_trans (by nlinarith only [h, split]) (lambda_ge_product hkd hj)

private theorem error_from_finite {d k j : ℕ} (hk : 4 ≤ k) (hkd : k ≤ d) (hs : j*2^k ≤ 2^d)
    (upper : lambdaFinite (d+k/2) d (j*2^k) ≤ 1-
      (1/2:ℝ)^k*(1-(1/2:ℝ)^(d-k))*(1-(1/2:ℝ)^(k/2))*
        ∏ i ∈ range (k/2-1), (1-(1/2:ℝ)^(k-(i+1)))) :
    |lambda d (j*2^k) - (1-(1-(1/2:ℝ)^(d-k))*(1/2:ℝ)^k)| ≤
      2*(1/2:ℝ)^k*(1/2:ℝ)^(k/2) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (lower_first_order hkd hs))]
  have hu := (lambda_le_finite (Nat.le_add_right d (k/2)) (j*2^k)).trans upper
  have cpos : 0 ≤ (1/2:ℝ)^k*(1-(1/2:ℝ)^(d-k)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have hh := mul_le_mul_of_nonneg_left (half_k_product k hk) cpos
  have nonneg : 0 ≤ (1/2:ℝ)^k*(1/2:ℝ)^(d-k)*(1/2:ℝ)^(k/2) := by positivity
  nlinarith only [hu, hh, nonneg]

private theorem half_floor_rpow (k : ℕ) : (1/2:ℝ)^(k/2) ≤ 2*(1/2:ℝ)^((k:ℝ)/2) := by
  have h : k ≤ (k/2+1)*2 := by omega
  have hr : (k:ℝ) ≤ ((k/2:ℕ)+1 : ℝ)*2 := by exact_mod_cast h
  have h' := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1)
    (show (k:ℝ)/2 ≤ ((k/2+1:ℕ):ℝ) by push_cast; linarith)
  rw [Real.rpow_natCast, pow_succ] at h'
  linarith

private theorem dyadic_error_scale (k : ℕ) :
    (1/2:ℝ)^k * (1/2:ℝ)^((k:ℝ)/2) = (1/2:ℝ)^(3*(k:ℝ)/2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<1/2)]
  congr 1
  ring

private theorem admissible_exponent {d k j : ℕ} (odd : Odd j) (hs : j*2^k ≤ 2^d) : k ≤ d := by
  have hj : 1 ≤ j := by obtain ⟨t,ht⟩ := odd; omega
  have powle := (Nat.mul_le_mul_right (2^k) hj).trans hs
  rw [Nat.one_mul] at powle
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powle

/-- Theorem 1.2. The same threshold and error constant work for all d,k,j
satisfying the paper's hypotheses. -/
theorem theorem_one_two {d k j : ℕ} (hk : 4 ≤ k) (odd : Odd j) (hs : j*2^k ≤ 2^d) :
    |lambda d (j*2^k) - (1-(1-(1/2:ℝ)^(d-k))*(1/2:ℝ)^k)| ≤
      4*(1/2:ℝ)^(3*(k:ℝ)/2) := by
  have hkd := admissible_exponent odd hs
  have finite := proposition_three_one (a := k/2) (by omega) (by omega) hkd odd
  have h := error_from_finite hk hkd hs finite
  have hh := mul_le_mul_of_nonneg_left (half_floor_rpow k) (by positivity : 0 ≤ 2*(1/2:ℝ)^k)
  rw [← dyadic_error_scale]
  linarith only [h, hh]

/-- The relative deficit tends to one along every family of admissible parameters
in which k and d-k tend to infinity. The odd multiplier j can vary freely. -/
theorem deficit_ratio_tendsto {ι : Type*} {l : Filter ι} (d k j : ι → ℕ)
    (hk : Tendsto k l atTop) (hgap : Tendsto (fun t => d t-k t) l atTop)
    (params : ∀ᶠ t in l, Odd (j t) ∧ j t*2^(k t) ≤ 2^(d t)) :
    Tendsto (fun t => (1-lambda (d t) (j t*2^(k t))) / (1/2:ℝ)^(k t)) l (𝓝 1) := by
  have gap := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).comp hgap
  have kt : Tendsto (fun t => (k t : ℝ)/2) l atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_div_const (by norm_num)
  have half := (tendsto_rpow_atTop_of_base_lt_one (1/2:ℝ) (by norm_num) (by norm_num)).comp kt
  have lo : Tendsto (fun t => 1-(1/2:ℝ)^(d t-k t)-4*(1/2:ℝ)^((k t:ℝ)/2)) l (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub gap |>.sub
      ((tendsto_const_nhds (x := (4:ℝ))).mul half)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (tendsto_const_nhds (x := (1:ℝ)))
  · filter_upwards [params, hk.eventually_ge_atTop 4] with t h ht
    have hi := (abs_le.mp (theorem_one_two ht h.1 h.2)).2
    rw [← dyadic_error_scale] at hi
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hi]
  · filter_upwards [params] with t h
    have low := lower_first_order (admissible_exponent h.1 h.2) h.2
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [low, show 0 ≤ (1/2:ℝ)^(d t-k t)*(1/2:ℝ)^(k t) by positivity]

end AffineStats
