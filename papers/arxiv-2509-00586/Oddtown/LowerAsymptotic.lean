import Oddtown.LowerPrescribed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Oddtown
open Filter Topology

/-- The correction term in Theorem 1.1 is sublinear for every fixed
number of prime factors and every fixed logarithmic exponent. -/
theorem blockCost_div_tendsto {ω : ℕ} (hω : 2≤ω) (D : ℕ) :
    Tendsto (fun n : ℕ => blockCost ω D n / n) atTop (𝓝 0) := by
  let a := scaleExponent ω
  have ha : 0<1-a := sub_pos.mpr (scaleExponent_range hω).2
  have low := (isLittleO_log_rpow_rpow_atTop (D:ℝ) ha).tendsto_div_nhds_zero
  have base : Tendsto (fun x : ℝ => Real.log x ^ D / x^(1-a) / Real.log 2^D) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,zero_div] using low.div_const (Real.log 2^D)
  change Tendsto ((fun x : ℝ => blockCost ω D x / x) ∘ (fun n : ℕ => (n:ℝ))) _ _
  apply Tendsto.comp (g:=fun x : ℝ => blockCost ω D x / x) _ tendsto_natCast_atTop_atTop
  apply base.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have prod : x^(1-a)*x^a=x := by rw [←Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  change Real.log x ^ D / x^(1-a) / Real.log 2 ^ D = x^a * (Real.log x / Real.log 2)^D / x
  rw [div_pow]
  field_simp [hx.ne',ne_of_gt (Real.rpow_pos_of_pos hx (1-a)),Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)]
  linear_combination (Real.log x ^ D) * prod.symm

end Oddtown
