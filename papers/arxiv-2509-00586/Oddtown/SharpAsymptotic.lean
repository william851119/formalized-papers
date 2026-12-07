import Oddtown.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Oddtown
open Filter Topology

/-- A fixed linear function of log₂ n is eventually bounded by every
fixed positive power of n. -/
theorem log_cost_below_power (a b : ℝ) {e : ℝ} (ep : 0<e) :
    ∀ᶠ n : ℕ in atTop, a*log₂ n+b ≤ (n:ℝ)^e := by
  have small := ((isLittleO_log_rpow_atTop ep).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t₁ : Tendsto (fun n : ℕ => (a/Real.log 2)*(Real.log n/(n:ℝ)^e)) atTop (𝓝 0) := by
    simpa using small.const_mul (a/Real.log 2)
  have grows := (tendsto_rpow_atTop ep).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t₂ : Tendsto (fun n : ℕ => b/(n:ℝ)^e) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=b)).div_atTop grows
  have both := (t₁.add t₂).eventually_lt_const (show (0:ℝ)+0<1 by norm_num)
  filter_upwards [both,eventually_gt_atTop 0] with n bound pos
  have np : (0:ℝ)<n := by exact_mod_cast pos
  apply (div_le_one (Real.rpow_pos_of_pos np e)).mp
  apply le_trans _ (le_of_lt bound)
  change (a*(Real.log n/Real.log 2)+b)/(n:ℝ)^e ≤ _ + _
  exact le_of_eq (by ring)

end Oddtown
