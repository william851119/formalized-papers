import EvenDegeneracy.FlexibleBlocks
import EvenDegeneracy.AsymptoticsRows
import EvenDegeneracy.RoundSizes

namespace EvenDegeneracy.Asymptotics
open Filter Real
open scoped Topology
noncomputable section

/-- Sizes of the reserve, the masked row certificate and the current block
for any sequence of block counts satisfying the paper's two Θ inequalities. -/
theorem general_block_sizes {b c C : ℝ} (hb : 0<b) (half : b<1/2) (hc : 0<c) (hC : 0<C)
    (s m : ℕ → ℕ) (lower : ∀ᶠ n : ℕ in atTop,c*(n:ℝ)^(1-b)≤s n)
    (upper : ∀ᶠ n : ℕ in atTop,(s n:ℝ)≤C*(n:ℝ)^(1-b))
    (side : ∀ᶠ n : ℕ in atTop,9*(n:ℝ)/20≤m n) :
    ∀ᶠ n : ℕ in atTop,
      (∀ R : ℕ,m n/(s n+1)≤R →
        blockRate c C*(n:ℝ)^b ≤ ((min (min (s n) R) (R.choose 2):ℕ):ℝ)) ∧
      (∀ N : ℕ,(N:ℝ)≤n/3 →
        blockRate c C*(n:ℝ)^b ≤ ((m n/(s n+1)-N/s n:ℕ):ℝ)) := by
  let r := blockRate c C
  have rp : 0<r := block_rate_pos hc hC
  have growth := (power_grows (show 0<1-b by linarith)).const_mul_atTop hc
  have enough := (power_grows hb).const_mul_atTop rp
  have sub := power_sublinear (show 1-b<1 by linarith)
  filter_upwards [lower,upper,side,growth.eventually_ge_atTop 10,enough.eventually_ge_atTop 3,
    sub.eventually_lt_const (show 0<1/(64*C) by positivity),eventually_ge_atTop (1:ℕ)] with n lo hi side many power small n1
  have large : 10≤s n := by exact_mod_cast (le_trans many lo : (10:ℝ)≤s n)
  have np : 0<(n:ℝ) := by exact_mod_cast n1
  have sm := (div_lt_iff₀ np).mp (show (n:ℝ)^(1-b)/n<1/(64*C) from small)
  have cap : (s n:ℝ)≤n/64 := hi.trans (by calc
    C*(n:ℝ)^(1-b) ≤ C*((1/(64*C))*n) := mul_le_mul_of_nonneg_left sm.le hC.le
    _ = _ := by field_simp)
  have one : 1≤(n:ℝ) := by exact_mod_cast n1
  exact ⟨fun R reserve => flexible_grid half.le hc hC one lo hi side large cap reserve power,
    fun N used => balanced_block_rate hC one hi side used large cap⟩

def flexibleBias (b r pstar : ℝ) (n : ℕ) := 4*(n:ℝ)^2*exp (-(2*r*pstar*(n:ℝ)^b))

theorem flexible_row_bias {b r pstar : ℝ} {n rows η : ℕ} (one : 1≤(n:ℝ)) (hp : 0≤pstar)
    (count : rows≤(n+1)^2) (grid : r*(n:ℝ)^b≤η) :
    (rows:ℝ)*exp (-2*η*pstar) ≤ flexibleBias b r pstar n := by
  have c : (rows:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast count
  apply mul_le_mul (show (rows:ℝ)≤4*(n:ℝ)^2 by nlinarith [sq_nonneg ((n:ℝ)-1)])
    (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right grid hp])) (exp_pos _).le (by positivity)

theorem flexible_row_small {b r pstar : ℝ} (hb : 0<b) (hr : 0<r) (hp : 0<pstar) :
    ∀ᶠ n : ℕ in atTop,32*(n:ℝ)*flexibleBias b r pstar n≤1 := by
  let c := 2*r*pstar
  have cp : 0<c := by dsimp [c]; positivity
  filter_upwards [polynomial_exp hb cp 128 3] with n h
  have upper : exp (-(c/2*(n:ℝ)^b))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by positivity) (rpow_nonneg (Nat.cast_nonneg n) b)))
  refine le_trans ?_ (h.trans upper)
  unfold flexibleBias
  dsimp only [c]
  exact (by ring : 32*(n:ℝ)*(4*(n:ℝ)^2*exp (-(2*r*pstar*(n:ℝ)^b)))=
    128*(n:ℝ)^3*exp (-(2*r*pstar*(n:ℝ)^b))).le

/-- Exponential loss after taking the union over all successful-prefix
deviations and all first failures in Proposition 4.3. -/
theorem flexible_run_loss {b r p : ℝ} (hb : 0<b) (half : b<1/2) (hr : 0<r) (hp : 0<p) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*(exp (-sqrt n)+4*exp (-(p*r/2*(n:ℝ)^b)))≤
      exp (-(K*(n:ℝ)^b)) := by
  let c := min 1 (p*r/2)
  have cp : 0<c := lt_min one_pos (by positivity)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [polynomial_exp hb cp 10 1,eventually_ge_atTop (1:ℕ)] with n bound h
  have one : 1≤(n:ℝ) := by exact_mod_cast h
  have pw := rpow_nonneg (Nat.cast_nonneg n) b
  have low : c*(n:ℝ)^b≤sqrt n := by
    rw [sqrt_eq_rpow]
    exact (mul_le_of_le_one_left pw (min_le_left ..)).trans (rpow_le_rpow_of_exponent_le one half.le)
  have scale := mul_le_mul_of_nonneg_right (min_le_right 1 (p*r/2)) pw
  have first := exp_le_exp.mpr (neg_le_neg low)
  have second := exp_le_exp.mpr (neg_le_neg scale)
  have ep := (exp_pos (-(c*(n:ℝ)^b))).le
  apply le_trans _ bound
  simp only [pow_one]
  have line : exp (-sqrt n)+4*exp (-(p*r/2*(n:ℝ)^b))≤5*exp (-(c*(n:ℝ)^b)) := by dsimp only [c] at *; linarith
  calc
    _ ≤ ((n:ℝ)+1)*(5*exp (-(c*(n:ℝ)^b))) := mul_le_mul_of_nonneg_left line (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right one ep]

end
end EvenDegeneracy.Asymptotics
