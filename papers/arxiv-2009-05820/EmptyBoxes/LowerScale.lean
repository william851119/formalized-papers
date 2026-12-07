import EmptyBoxes.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EmptyBoxes
open Real
noncomputable section

/-- Full side length of the cube of volume R/n. -/
def side (d n : ℕ) (R : ℝ) : ℝ := (R/n)^(1/(d:ℝ))

theorem side_pos {d n : ℕ} {R : ℝ} (hn : 0<n) (hr : 0<R) : 0<side d n R :=
  rpow_pos_of_pos (div_pos hr (by exact_mod_cast hn)) _

theorem side_pow {d n : ℕ} (hd : 0<d) {R : ℝ} (hr : 0≤R) :
    (side d n R)^d=R/n := by
  unfold side
  rw [←Real.rpow_natCast _ d,←Real.rpow_mul (by positivity),
    one_div_mul_cancel (by exact_mod_cast hd.ne'),Real.rpow_one]

private theorem twice_le_two_pow (d : ℕ) (hd : 0<d) : 2*d≤2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem side_le {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    side d n (2*d)≤2*(n:ℝ)^(-1/(d:ℝ)) := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have bound : (2:ℝ)*d≤(2:ℝ)^d := by exact_mod_cast twice_le_two_pow d hd
  have root : ((2:ℝ)*d)^(1/(d:ℝ))≤2 := by
    refine (Real.rpow_le_rpow (by positivity) bound (by positivity)).trans_eq ?_
    rw [←Real.rpow_natCast (2:ℝ) d,←Real.rpow_mul (by norm_num),
      mul_one_div_cancel dp.ne',Real.rpow_one]
  rw [side,Real.div_rpow (by positivity) np.le,neg_div,Real.rpow_neg np.le,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right root (by positivity)

/-- The finite-n estimate of Theorem 1 follows by Bernoulli's
inequality and the linear lower bound on the exponential. -/
theorem simple_weight_constant {d : ℕ} {w y : ℝ} (hw : 0≤w) (hy : 0≤y) (sw : w≤2*y)
    (small : 4*(d:ℝ)*y<1) :
    (1-4*(d:ℝ)*y)/exp 1 ≤ exp (-(1/(1-w)^d)) := by
  let x := 2*(d:ℝ)*y
  have xp : 0≤x := by dsimp [x]; positivity
  have half : x<1/2 := by dsimp [x]; linarith
  have dw : (d:ℝ)*w≤x := by dsimp [x]; nlinarith only [mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg d)]
  by_cases hd : d=0
  · simp [hd,exp_neg]
  have dp : (1:ℝ)≤d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have w1 : w<1 := by nlinarith only [half,dw,mul_le_mul_of_nonneg_right dp hw]
  have bern : 1-x≤(1-w)^d := by
    have h := one_add_mul_sub_le_pow (a:=1-w) (by linarith) d
    linarith
  have ratio : x/(1-x)≤2*x := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right half.le xp]
  have minus : -(1/(1-x)) = -1+(-(x/(1-x))) := by
    field_simp [show 1-x≠0 by linarith]
    ring
  calc
    _ = (exp 1)⁻¹*(1-2*x) := by dsimp [x]; ring
    _ ≤ (exp 1)⁻¹*exp (-(x/(1-x))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (exp_pos _).le)
      linarith [Real.add_one_le_exp (-(x/(1-x)))]
    _ = exp (-(1/(1-x))) := by rw [minus,exp_add,exp_neg (1:ℝ)]
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (one_div_le_one_div_of_le (by linarith) bern))

end
end EmptyBoxes
