import EvenDegeneracy.PrefixConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace EvenDegeneracy.Concentration
open Finset Random Real Filter
open scoped Classical Topology
noncomputable section

/-- For a completed U-prefix of at most n rounds, the optimized Chernoff
parameter gives the exp(−√n) tail at deviation n^(3/4). -/
theorem prefix_tail_sqrt {n k : ℕ} (large : 16≤n) (kn : k≤n)
    (w : (Fin k → Bit) → ℝ) {ε : ℝ} (pos : 0≤ε) (bias : (n:ℝ)*ε≤1)
    (upper : ∀ x, w x≤(1/2+ε)^k) :
    (∑ x,if (n:ℝ)^(3/4:ℝ) ≤ |deviation x| then w x else 0) ≤ exp (-(sqrt n)) := by
  let t := (n:ℝ)^(3/4:ℝ)
  let u := 4*t/n
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have kt : (k:ℝ)≤n := by exact_mod_cast kn
  have tp : 0≤t := rpow_nonneg np.le _
  have up : 0≤u := by dsimp [u]; positivity
  have factor : (2*(1/2+ε))^k ≤ exp 2 := by
    calc
      _ ≤ (exp (2*ε))^k := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (2*ε)]) _
      _ = exp ((k:ℝ)*(2*ε)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right kt pos])
  have tsq : t^2/n=sqrt n := by
    change ((n:ℝ)^(3/4:ℝ))^2/n=sqrt n
    rw [←rpow_mul_natCast np.le,show (3/4:ℝ)*(2:ℕ)=1/2+1 by norm_num,
      rpow_add np,rpow_one,mul_div_cancel_right₀ _ np.ne',sqrt_eq_rpow]
  have decrease : (k:ℝ)*u^2/8-u*t ≤ -2*sqrt n := by
    calc
      _ ≤ (n:ℝ)*u^2/8-u*t := by nlinarith [mul_le_mul_of_nonneg_right kt (sq_nonneg u)]
      _ = -2*(t^2/n) := by dsimp [u]; field_simp; ring
      _ = _ := by rw [tsq]
  have rs : 4≤sqrt n := by
    rw [Real.le_sqrt (by norm_num) np.le]
    exact_mod_cast large
  have two : 2≤exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  apply (prefix_tail w (by linarith : 0≤1/2+ε) up upper).trans
  calc
    _ ≤ (exp 1*exp 2)*exp (-2*sqrt n) := mul_le_mul
      (mul_le_mul two factor (by positivity) (exp_pos _).le) (exp_le_exp.mpr decrease)
      (exp_pos _).le (by positivity)
    _ = exp ((1+2)+(-2*sqrt n)) := by rw [exp_add,exp_add]
    _ ≤ _ := exp_le_exp.mpr (by linarith)

end
end EvenDegeneracy.Concentration
