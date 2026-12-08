import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace VertexMinor.Fair
open Real Filter
noncomputable section

def rate : ℝ := logb 2 (4/3)
def fairError (k n : ℕ) : ℝ :=
  (n:ℝ)^k * 2^(k.choose 2) * (8*2^(8*k)*(3/4)^(n-k) + 2^(k.choose 2)*(17/32)^(n-k))

theorem rate_bounds : 2/5≤rate ∧ rate≤1/2 := by
  have lower := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2≤(4/3:ℝ)^5)
  have upper := Real.log_le_log (by norm_num : (0:ℝ)<(4/3:ℝ)^2) (by norm_num : (4/3:ℝ)^2≤2)
  rw [log_pow,log_pow] at lower
  rw [log_pow] at upper
  have pos := log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · apply (le_div_iff₀ pos).mpr; push_cast at lower; linarith
  · apply (div_le_iff₀ pos).mpr; push_cast at upper; linarith

private theorem pow_to_log (x : ℝ) (hx : 0<x) (k : ℕ) : x^k=(2:ℝ)^((k:ℝ)*logb 2 x) := by
  rw [mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_logb (by norm_num) (by norm_num) hx,
    Real.rpow_natCast]

private theorem quarters (r : ℕ) : (3/4:ℝ)^r=(2:ℝ)^(-rate*r) := by
  have lr : logb 2 (3/4:ℝ) = -rate := by
    rw [show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,logb_inv]; rfl
  rw [pow_to_log _ (by norm_num) r,lr,mul_comm]

theorem choose_bound (k : ℕ) : (k.choose 2:ℝ) ≤ (k:ℝ)^2/2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    nlinarith

/-- Comparison of the two exponential contributions before taking limits. -/
theorem fairError_bound (k n : ℕ) (pos : 0<n) (kn : k≤n)
    (small : (k.choose 2:ℝ)≤rate*((n-k:ℕ):ℝ)) :
    fairError k n ≤ (2:ℝ)^((k:ℝ)^2/2-rate*n + k*logb 2 n+9*k+4) := by
  let B := (2:ℝ)^(k.choose 2)*(3/4)^(n-k)
  have eq : B=(2:ℝ)^((k.choose 2:ℝ)-rate*(n-k:ℕ)) := by
    dsimp only [B]
    rw [←Real.rpow_natCast (2:ℝ) (k.choose 2),quarters,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  have ble : B≤1 := by rw [eq]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have b0 : 0≤B := by dsimp [B]; positivity
  have prob_le := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/32) (by norm_num : (17/32:ℝ)≤(3/4)^2) (n-k)
  have cap : (n:ℝ)^k*2^(k.choose 2)*(2^(k.choose 2)*(17/32:ℝ)^(n-k)) ≤ (n:ℝ)^k*B := by
    calc
      _ ≤ (n:ℝ)^k*2^(k.choose 2)*(2^(k.choose 2)*((3/4:ℝ)^2)^(n-k)) := by gcongr
      _ = (n:ℝ)^k*(B*B) := by dsimp [B]; rw [←pow_mul, Nat.mul_comm 2 (n-k),pow_mul]; ring
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0≤(n:ℝ)^k) (mul_nonneg b0 (sub_nonneg.mpr ble))]
  have pref : 8*(2:ℝ)^(8*k)+1≤(2:ℝ)^(8*k+4) := by
    rw [pow_add]; norm_num
    linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=8*k)]
  calc
    fairError k n ≤ ((n:ℝ)^k*B)*(8*(2:ℝ)^(8*k)+1) := by
      unfold fairError
      dsimp only [B] at *
      nlinarith only [cap]
    _ ≤ ((n:ℝ)^k*B)*(2:ℝ)^(8*k+4) := mul_le_mul_of_nonneg_left pref (mul_nonneg (by positivity) b0)
    _ = (2:ℝ)^((k:ℝ)*logb 2 n + ((k.choose 2:ℝ)-rate*(n-k:ℕ))+(8*k+4:ℕ)) := by
      rw [pow_to_log n (by exact_mod_cast pos) k,eq,←Real.rpow_natCast (2:ℝ) (8*k+4),
        ←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast [Nat.cast_sub kn]
      nlinarith [choose_bound k,mul_nonneg (sub_nonneg.mpr rate_bounds.2) (show 0≤(k:ℝ) by positivity)]

/-- Uniform control of the target-set and pattern enumeration overhead. -/
theorem enumeration_small {δ : ℝ} (hδ : 0<δ) : ∀ᶠ n : ℕ in atTop, ∀k : ℕ, (k:ℝ)^2≤n →
    k*logb 2 n + 9*k+4≤δ*n := by
  let L := log 2
  have lp : 0<L := log_pos (by norm_num)
  have logs := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound (mul_pos (half_pos hδ) lp)
  have large := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (26/δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually logs,large,eventually_ge_atTop (1:ℕ)] with n bound huge hn
  intro k hk
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have s1 : 1≤sqrt n := by simpa using Real.sqrt_le_sqrt n1
  have sq := sq_sqrt (show 0≤(n:ℝ) by positivity)
  have ksmall : (k:ℝ)≤sqrt n := by nlinarith [sqrt_nonneg (n:ℝ)]
  change 26/δ≤sqrt n at huge
  have hδs := (div_le_iff₀ hδ).mp huge
  have lbound : logb 2 n≤δ/2*sqrt n := by
    change ‖log (n:ℝ)‖≤δ/2*L*‖(n:ℝ)^(1/2:ℝ)‖ at bound
    rw [←sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg n1),
      abs_of_nonneg (sqrt_nonneg _)] at bound
    apply (div_le_iff₀ lp).mpr
    linarith
  have cost := mul_le_mul ksmall lbound (logb_nonneg (by norm_num) n1) (sqrt_nonneg _)
  nlinarith [mul_nonneg (sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr hδs),
    congrArg (fun z : ℝ=>δ*z) sq,cost]

end
end VertexMinor.Fair
