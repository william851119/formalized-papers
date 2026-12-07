import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AlmostNets
open Real

/-- The common degree of the coordinate polynomials on page 3. -/
noncomputable def radixDegree (q d : ℕ) : ℕ := ⌈2*logb q d+2⌉₊

private theorem le_base_pow (q : ℕ) (hq : 2≤q) (k : ℕ) : k+1 ≤ q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul_left (q^k) hq
    omega

theorem radix_degree_bounds (q d : ℕ) (hq : 2≤q) (hd : 2≤d) :
    3 ≤ radixDegree q d ∧ radixDegree q d ≤ 2*d ∧ (q*d)^2 ≤ q^radixDegree q d := by
  have qb : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have db : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have pos := logb_pos qb db
  have lower := Nat.le_ceil (2*logb (q:ℝ) d+2)
  change _ ≤ (radixDegree q d:ℝ) at lower
  have lb : 2 < (radixDegree q d:ℝ) := by linarith
  obtain ⟨k, dk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  have lg : logb (q:ℝ) d ≤ k := by
    apply (logb_le_iff_le_rpow qb (by positivity)).2
    rw [rpow_natCast,dk]
    exact_mod_cast le_base_pow q hq k
  have ub : radixDegree q d ≤ 2*d := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [dk,Nat.cast_succ] at lg ⊢
    linarith
  refine ⟨by exact_mod_cast lb,ub,?_⟩
  have logeq : logb (q:ℝ) (((q:ℝ)*d)^2) = 2*logb q d+2 := by
    rw [logb_pow,logb_mul (by positivity) (by positivity),logb_self_eq_one qb]
    ring
  rw [← logeq] at lower
  have expbd := (logb_le_iff_le_rpow qb (by positivity)).mp lower
  rw [rpow_natCast] at expbd
  exact_mod_cast expbd

theorem degree_supply (q d : ℕ) (hq : 2≤q) (hd : 2≤d) :
    radixDegree q d*d+q^(radixDegree q d/2+1) ≤ q^radixDegree q d := by
  let t := radixDegree q d
  obtain ⟨lb,ub,large⟩ := radix_degree_bounds q d hq hd
  change 3 ≤ t at lb
  change t ≤ 2*d at ub
  change (q*d)^2 ≤ q^t at large
  have low : q^(t/2+1)*2 ≤ q^t := calc
    _ ≤ q^(t/2+1)*q := Nat.mul_le_mul_left _ hq
    _ = q^(t/2+2) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have qd := Nat.mul_le_mul_right d hq
  have sq := Nat.pow_le_pow_left qd 2
  have td := Nat.mul_le_mul_right d ub
  have full : 2*(t*d) ≤ q^t := by nlinarith only [large,sq,td]
  change t*d+q^(t/2+1) ≤ q^t
  omega

/-- The ceiling in the degree choice costs less than one extra digit block. -/
theorem radix_degree_log (q d : ℕ) (hq : 2≤q) (hd : 2≤d) :
    (radixDegree q d:ℝ)*log q ≤ 2*log d+3*log q := by
  have qb : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have db : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have h := Nat.ceil_lt_add_one (by linarith [logb_pos qb db] : 0 ≤ 2*logb (q:ℝ) d+2)
  change (radixDegree q d:ℝ) < _ at h
  have gain := mul_lt_mul_of_pos_right h (log_pos qb)
  rw [logb] at gain
  have id := div_mul_cancel₀ (log (d:ℝ)) (log_pos qb).ne'
  linarith

end AlmostNets
