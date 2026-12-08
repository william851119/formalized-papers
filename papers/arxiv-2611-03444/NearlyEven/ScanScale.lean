import NearlyEven.BitProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace NearlyEven.Scan
open Filter Real
open scoped Topology

/-- The factor counting separated pairs of (t+1)-sets in Lemma 2.5
is absorbed by half of the exponential saving. -/
theorem eventual_choices {q : ℝ} (hq : 0<q) (h1 : q<1) :
    ∀ᶠ s : ℕ in atTop, (s:ℝ)^(2*⌈sqrt (s:ℝ)⌉₊+2) ≤ (1-q)^(-(s:ℝ)/2) := by
  have bp : 0<1-q := by linarith
  have logneg : log (1-q)<0 := log_neg bp (by linarith)
  let c := -log (1-q)/12
  have cp : 0<c := by dsimp [c]; linarith
  have natBound := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)).bound cp
  filter_upwards [eventually_ge_atTop 1,natBound] with s hs h
  change ‖log (s:ℝ)‖ ≤ c*‖(s:ℝ)^(1/2:ℝ)‖ at h
  have one : (1:ℝ)≤s := by exact_mod_cast hs
  have pos : (0:ℝ)<s := by linarith
  have root : (1:ℝ)≤sqrt s := le_sqrt_of_sq_le (by simpa using one)
  have ceiling := Nat.ceil_lt_add_one (sqrt_nonneg (s:ℝ))
  have count : ((2*⌈sqrt (s:ℝ)⌉₊+2:ℕ):ℝ) ≤ 6*sqrt s := by push_cast; linarith
  have logn := log_nonneg one
  rw [Real.norm_eq_abs,abs_of_nonneg logn,Real.norm_eq_abs,←sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] at h
  have combined := mul_le_mul h count (Nat.cast_nonneg _) (mul_nonneg cp.le (sqrt_nonneg _))
  rw [←rpow_natCast, rpow_def_of_pos pos, rpow_def_of_pos bp,exp_le_exp]
  dsimp [c] at combined
  nlinarith only [combined,congrArg (fun z=>log (1-q)*z) (sq_sqrt pos.le)]

end NearlyEven.Scan
