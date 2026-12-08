import VertexMinor.FairScalar

namespace VertexMinor.Fair
open Real Filter
noncomputable section

private theorem absorb {k n : ℕ} {δ : ℝ} (hn : 1≤n) (square : (k:ℝ)^2≤n)
    (overhead : k*logb 2 n+9*k+4≤δ*n) (reserve : (k:ℝ)^2/2≤(rate-δ)*n) :
    fairError k n≤(2:ℝ)^((k:ℝ)^2/2-(rate-δ)*n) := by
  have kn : k≤n := (Nat.le_pow (by decide : 0<2)).trans (by exact_mod_cast square)
  have nonneg := mul_nonneg (show 0≤(k:ℝ) by positivity)
    (Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by exact_mod_cast hn : (1:ℝ)≤n))
  have small : (k.choose 2:ℝ) ≤ rate*↑(n-k) := by
    rw [Nat.cast_sub kn]
    nlinarith [choose_bound k,mul_nonneg (sub_nonneg.mpr rate_bounds.2) (show 0≤(k:ℝ) by positivity)]
  apply (fairError_bound k n hn kn small).trans
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

/-- The asymptotic exponent with the threshold constant of the fair-graph theorem [1]. -/
theorem sharp_fairError {C ε : ℝ} (hc : 0<C) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀n : ℕ, (1+C)*(k:ℝ)^2/(2*logb 2 (4/3)) ≤ n →
      fairError k n ≤ (2:ℝ)^(-(1-ε)*C*(k:ℝ)^2/2) := by
  let t := min ε 1
  let δ := rate * (t*C)/(2*(1+C))
  have rt : 0<rate := lt_of_lt_of_le (by norm_num : (0:ℝ)<2/5) rate_bounds.1
  have tp : 0<t := lt_min he zero_lt_one
  have tone : t≤1 := min_le_right ..
  have te : t≤ε := min_le_left ..
  have dpos : 0<δ := div_pos (mul_pos rt (mul_pos tp hc)) (by positivity)
  have slack : 0≤rate-δ := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(1+C))).mpr
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tone hc.le) rt.le,
      mul_nonneg rt.le hc.le]
  obtain ⟨N,cost⟩ := eventually_atTop.mp (enumeration_small dpos)
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk
  intro n threshold
  change (1+C)*(k:ℝ)^2/(2*rate)≤n at threshold
  have h := (div_le_iff₀ (by positivity : 0<2*rate)).mp threshold
  have space : (k:ℝ)^2≤n := by
    nlinarith [mul_nonneg hc.le (sq_nonneg (k:ℝ)),mul_le_mul_of_nonneg_right rate_bounds.2
      (show 0≤(n:ℝ) by positivity)]
  have kn : k≤n := (Nat.le_pow (by decide : 0<2)).trans (by exact_mod_cast space)
  have Nn : N≤n := by omega
  have hn : 1≤n := by omega
  have eq : (rate-δ)*((1+C)*(k:ℝ)^2/(2*rate))=(1+C-t*C/2)*(k:ℝ)^2/2 := by
    dsimp [δ]
    field_simp [ne_of_gt rt,show (1+C)≠0 by linarith]
  have gain := mul_le_mul_of_nonneg_left threshold slack
  rw [eq] at gain
  have remain : (k:ℝ)^2/2≤(rate-δ)*n := by
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (mul_nonneg hc.le (sub_nonneg.mpr tone)),
      mul_nonneg (sq_nonneg (k:ℝ)) hc.le]
  apply (absorb hn space (cost n Nn k space) remain).trans
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_nonneg (mul_nonneg hc.le (sq_nonneg (k:ℝ))) (sub_nonneg.mpr te),
    mul_nonneg (mul_nonneg hc.le (sq_nonneg (k:ℝ))) tp.le]

/-- Uniform fair-graph estimate used inside the biased-graph proof. -/
theorem uniform_fairError : ∀ᶠ s : ℕ in atTop, ∀k : ℕ, (k:ℝ)^2≤s/500 →
    fairError k s≤(2:ℝ)^(-(s:ℝ)*0.32) := by
  filter_upwards [enumeration_small (by norm_num : (0:ℝ)<1/20),eventually_ge_atTop (1:ℕ)] with s cost hs
  intro k hk
  have spos : 0≤(s:ℝ) := by positivity
  have space : (k:ℝ)^2≤s := by linarith
  have margin := mul_le_mul_of_nonneg_right rate_bounds.1 spos
  have exceed : (k:ℝ)^2/2≤(rate-1/20)*s := by linarith
  apply (absorb hs space (cost k space) exceed).trans
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

end
end VertexMinor.Fair
