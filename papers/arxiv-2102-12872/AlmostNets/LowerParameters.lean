import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The integer subset size used in the second regime of Theorem 2. -/

namespace AlmostNets
open Real

/-- Each factor in the decreasing-factorial expression is at least d/k. -/
theorem binomial_ratio_pow (d k : ℕ) (hk : k ≤ d) :
    ((d:ℝ)/k)^k ≤ d.choose k := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    have k_le : k ≤ d := by omega
    by_cases zero : k=0
    · subst k; simp
    have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have kp' : 0 < (k:ℝ)+1 := by positivity
    have ratio : ((d:ℝ)+1)/((k:ℝ)+1) ≤ (d:ℝ)/k := by
      apply (div_le_div_iff₀ kp' kp).2
      nlinarith only [show (k:ℝ)≤d by exact_mod_cast k_le]
    have power := (pow_le_pow_left₀ (by positivity) ratio k).trans (ih d k_le)
    have identity : ((d:ℝ)+1)*(d.choose k:ℝ) = ((d+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    rw [Nat.cast_succ,Nat.cast_succ,pow_succ]
    calc
      _ ≤ (d.choose k:ℝ) * (((d:ℝ)+1)/((k:ℝ)+1)) := mul_le_mul_of_nonneg_right power (by positivity)
      _ = _ := by rw [← mul_div_assoc,div_eq_iff kp'.ne']; linarith only [identity]

/-- On the interval d/y ≥ e, enlarging the real subset size increases the log lower bound. -/
theorem mul_log_ratio_mono {d x y : ℝ} (hx : 0<x) (xy : x≤y) (hd : Real.exp 1 ≤ d/y) :
    x * log (d/x) ≤ y * log (d/y) := by
  have hy := hx.trans_le xy
  have dp : 0<d := (div_pos_iff_of_pos_right hy).1 ((exp_pos 1).trans_le hd)
  have loglo : 1 ≤ log (d/y) := (le_log_iff_exp_le (div_pos dp hy)).2 hd
  have split : log (d/x) = log (d/y) + log (y/x) := by
    rw [← log_mul (div_ne_zero dp.ne' hy.ne') (div_ne_zero hy.ne' hx.ne')]
    field_simp
  have inc := log_le_sub_one_of_pos (div_pos hy hx)
  have product := mul_le_mul_of_nonneg_left inc hx.le
  have cancel : x*(y/x)=y := by field_simp
  rw [split]
  nlinarith only [product,cancel,mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr loglo)]

noncomputable def subsetParameter (d : ℕ) (u : ℝ) : ℝ :=
  2*u / (log d - log u)

/-- With u=log(1/ε), the rounded parameter satisfies the binomial threshold
and the allowed range in Lemma 4. -/
theorem rounded_parameter (d : ℕ) (u : ℝ) (hd : 8 ≤ d) (hu : 0<u) (upper : u ≤ (d:ℝ)/8) :
    let k := subsetParameter d u
    1 ≤ ⌈k⌉₊ ∧ 2*⌈k⌉₊ ≤ d ∧ 2*u ≤ log (d.choose ⌈k⌉₊) := by
  let k := subsetParameter d u
  let K := ⌈k⌉₊
  change 1 ≤ K ∧ 2*K ≤ d ∧ 2*u ≤ log (d.choose K)
  have d8 : 8 ≤ (d:ℝ) := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by positivity
  have den : 2 ≤ log d - log u := by
    rw [← log_div dp.ne' hu.ne']
    have eight : 8 ≤ (d:ℝ)/u := (le_div_iff₀ hu).2 (by linarith)
    have base : 2 ≤ log (8:ℝ) := by
      rw [show (8:ℝ)=2^3 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_two_gt_d9]
    exact base.trans (log_le_log (by norm_num) eight)
  have pos : 0<k := div_pos (by positivity) (by linarith : 0 < log d - log u)
  have ku : k ≤ u := (div_le_iff₀ (by linarith : 0 < log d - log u)).2 (by nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr den)])
  have lower : k ≤ (K:ℝ) := Nat.le_ceil _
  have upp : (K:ℝ) < k+1 := Nat.ceil_lt_add_one pos.le
  have Kp : 0 < (K:ℝ) := pos.trans_le lower
  have room : 2*K ≤ d := by exact_mod_cast (show 2*(K:ℝ)≤d by linarith)
  refine ⟨by exact_mod_cast (Nat.pos_of_ne_zero (fun h ↦ by simp [h] at Kp)),room,?_⟩
  have kd : (K:ℝ) ≤ (d:ℝ)/4 := by linarith
  have ratio : exp 1 ≤ (d:ℝ)/K := (le_div_iff₀ Kp).2 (by nlinarith only [kd,mul_le_mul_of_nonneg_right exp_one_lt_three.le Kp.le,Kp])
  have fromk : 2*u ≤ k*log ((d:ℝ)/k) := by
    have logle := log_le_log (div_pos dp hu) (div_le_div_of_nonneg_left dp.le pos ku)
    have id : k*(log d-log u)=2*u := div_mul_cancel₀ _ (by linarith : log d-log u≠0)
    rw [log_div dp.ne' hu.ne'] at logle
    nlinarith only [id,mul_le_mul_of_nonneg_left logle pos.le]
  have logbin := log_le_log (pow_pos (div_pos dp Kp) K) (binomial_ratio_pow d K (by omega))
  rw [log_pow] at logbin
  exact fromk.trans ((mul_log_ratio_mono pos lower ratio).trans logbin)

end AlmostNets
