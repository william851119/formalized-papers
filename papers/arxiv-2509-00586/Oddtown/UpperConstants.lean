import Oddtown.Basic
import Mathlib.Tactic.IntervalCases

namespace Oddtown

private theorem power_comparison {a r b : ℕ} (positive : 0<a)
    (step : (a+1)^r≤2*a^r) (base : a^r≤2^(a+b)) (n : ℕ) (hn : a≤n) :
    n^r≤2^(n+b) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have grows : (n+1)^r≤2*n^r := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos positive r)
      calc
        a^r*(n+1)^r = (a*(n+1))^r := (mul_pow ..).symm
        _ ≤ ((a+1)*n)^r := Nat.pow_le_pow_left (by nlinarith) _
        _ = (a+1)^r*n^r := mul_pow ..
        _ ≤ (2*a^r)*n^r := Nat.mul_le_mul_right _ step
        _ = a^r*(2*n^r) := by ring
    rw [show n+1+b=n+b+1 by omega,pow_succ]
    exact grows.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

private theorem log_comparison {n r b : ℕ} (hn : 0<n) (bound : n^r≤2^(n+b)) :
    (r:ℝ)*log₂ n ≤ n+b := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have lifted : (n:ℝ)^r ≤ (2:ℝ)^(n+b) := by exact_mod_cast bound
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (pow_pos pos r) lifted
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    mul_one,Nat.cast_add,log₂] using h

/-- Numerical comparisons for all n ≥ 4 in the small-complement branches
of Theorem 1.2. -/
theorem theorem1_2_constants {n : ℕ} (hn : 4≤n) :
    2*log₂ n ≤ n ∧ 6*log₂ n ≤ n+11 ∧ 8*log₂ n ≤ n+22 := by
  have first := power_comparison (a:=4) (r:=2) (b:=0) (by decide) (by decide) (by decide) n hn
  have second : n^6≤2^(n+11) := by
    by_cases h : 9≤n
    · exact power_comparison (a:=9) (by decide) (by decide) (by decide) n h
    · interval_cases n <;> decide
  have third : n^8≤2^(n+22) := by
    by_cases h : 12≤n
    · exact power_comparison (a:=12) (by decide) (by decide) (by decide) n h
    · interval_cases n <;> decide
  have p : 0<n := by omega
  exact ⟨by simpa using log_comparison p first,by simpa using log_comparison p second,
    by simpa using log_comparison p third⟩

end Oddtown
