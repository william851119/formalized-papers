import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SmallVC

/-- A binomial coefficient bounds a fixed power from below when its
smallest descending factor is at least a fixed proportion of n. -/
theorem pow_le_scaled_choose {n t m k : ℕ} (bound : n ≤ t*(m+1-k)) :
    n^k ≤ (t^k*k.factorial)*m.choose k := by
  calc
    _ ≤ (t*(m+1-k))^k := Nat.pow_le_pow_left bound k
    _ = t^k*(m+1-k)^k := mul_pow ..
    _ ≤ t^k*m.descFactorial k := Nat.mul_le_mul_left _ (m.pow_sub_le_descFactorial k)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

/-- Final case split of Theorem 5.2. If there are many vertices outside
the good set, their d-subsets absorb the exceptional members. Otherwise
the missing (d−1)-subsets of the good set do so. -/
theorem stability_arithmetic (d : ℕ) (hd : 2≤d) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ g m : ℕ, g≤n →
      m+(n-1-g).choose d ≤ (n-1).choose d + 6*(n-g)*n^(d-2) →
      m+(g-1).choose (d-1) ≤ (n-1).choose d + 6*(n-g)*n^(d-2) →
      (m:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-1) := by
  let A := 4^(d-1)*(d-1).factorial
  let T := 12*A
  let H := (2*T)^d*d.factorial
  have Apos : 0<A := by dsimp [A]; positivity
  have Tpos : 0<T := by dsimp [T]; positivity
  have Hpos : 0<H := by dsimp [H]; positivity
  let N := max (2*T*(d+1)) (max (4*(d+1)) (7*H))
  refine ⟨1/(2*A),by positivity,N,?_⟩
  intro n hn g m gn far near
  have nT : 2*T*(d+1)≤n := (le_max_left ..).trans hn
  have n4 : 4*(d+1)≤n := ((le_max_left ..).trans (le_max_right ..)).trans hn
  have nH : 7*H≤n := ((le_max_right ..).trans (le_max_right ..)).trans hn
  have step : n^(d-2)*n=n^(d-1) := by rw [←pow_succ,show d-2+1=d-1 by omega]
  have pred : n^(d-1)*n=n^d := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]
  let z := (n-1).choose d
  let err := 6*(n-g)*n^(d-2)
  have result : 2*A*m+n^(d-1) ≤ 2*A*z := by
    by_cases few : T*(n-g)≤n
    · have r : 2≤T := by dsimp [T]; omega
      have tlim := (Nat.mul_le_mul_right (n-g) r).trans few
      have room : n≤4*((g-1)+1-(d-1)) := by omega
      have gain : n^(d-1) ≤ A*(g-1).choose (d-1) := pow_le_scaled_choose room
      have error : 2*A*err ≤ n^(d-1) := by
        calc _ = n^(d-2)*(T*(n-g)) := by dsimp [T,err]; ring
             _ ≤ n^(d-2)*n := Nat.mul_le_mul_left _ few
             _ = _ := step
      change m+_ ≤ z+err at near
      have scale := Nat.mul_le_mul_left (2*A) near
      nlinarith only [gain,error,scale]
    · have big : n ≤ T*(n-g) := Nat.le_of_not_ge few
      have need : 2*(d+1) ≤ n-g := by
        apply Nat.le_of_mul_le_mul_left _ Tpos
        calc T*(2*(d+1)) = 2*T*(d+1) := by ring
             _ ≤ _ := nT.trans big
      have lower : n≤(2*T)*((n-1-g)+1-d) := by
        apply big.trans
        calc T*(n-g) ≤ T*(2*((n-1-g)+1-d)) := Nat.mul_le_mul_left _ (by omega)
             _ = _ := by ring
      have power : n^d ≤ H*(n-1-g).choose d := pow_le_scaled_choose lower
      have largeGain : 7*n^(d-1) ≤ (n-1-g).choose d := by
        apply Nat.le_of_mul_le_mul_left _ Hpos
        calc _ = n^(d-1)*(7*H) := by ring
             _ ≤ n^(d-1)*n := Nat.mul_le_mul_left _ nH
             _ = n^d := pred
             _ ≤ _ := power
      have error : err≤6*n^(d-1) := by
        calc _ = 6*(n^(d-2)*(n-g)) := by dsimp [err]; ring
             _ ≤ 6*(n^(d-2)*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
             _ = _ := by rw [step]
      change m+_ ≤ z+err at far
      have small : m+n^(d-1)≤z := by omega
      have := Nat.mul_le_mul_left (2*A) small
      have := Nat.mul_le_mul_right (n^(d-1)) (show 1≤2*A by omega)
      nlinarith
  have cast := (Nat.cast_le (α:=ℝ)).mpr result
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cast
  apply le_sub_iff_add_le.mpr
  have nz : (0:ℝ)<2*A := by positivity
  rw [one_div,inv_mul_eq_div]
  have room : (n:ℝ)^(d-1)/(2*A) ≤ (z:ℝ)-m := (div_le_iff₀ nz).mpr (by nlinarith only [cast])
  change (m:ℝ)+_ ≤ (z:ℝ)
  linarith

end SmallVC
