import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RedBlue
open Finset

/-- Equation (2). The last blue point brings its sector across one third
of the red count, with the red apex included in the latter. -/
theorem good_sector_product {r b : ℕ} (hr : 2 ≤ r) (hit : b = (r+2)/3) :
    2*r^2 ≤ 9*(b*(r-b)) := by
  have lo : r ≤ 3*b := by omega
  have hi : 3*b ≤ 2*r := by omega
  have br : b ≤ r := by omega
  zify [br] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- The total contribution of pairwise disjoint good sectors, using the
convexity step in the proof of Theorem 1. -/
theorem sector_sum_bound {ι : Type*} {s : Finset ι} (r t : ι → ℕ) {n T : ℕ}
    (covered : n ≤ 4 * ∑ i ∈ s, r i)
    (good : ∀ i ∈ s, 2 * (r i)^2 ≤ 9 * t i)
    (total : ∑ i ∈ s, t i ≤ T) : n^2 ≤ 72 * s.card * T := by
  have squares : 2 * ∑ i ∈ s, (r i)^2 ≤ 9*T := by
    calc 2 * ∑ i ∈ s, (r i)^2 = ∑ i ∈ s, 2*(r i)^2 := mul_sum ..
         _ ≤ ∑ i ∈ s, 9*t i := sum_le_sum good
         _ = 9 * ∑ i ∈ s, t i := (mul_sum ..).symm
         _ ≤ _ := Nat.mul_le_mul_left _ total
  calc n^2 ≤ (4 * ∑ i ∈ s, r i)^2 := Nat.pow_le_pow_left covered 2
       _ = 16 * (∑ i ∈ s, r i)^2 := by ring
       _ ≤ 16 * (s.card * ∑ i ∈ s, (r i)^2) := by
         apply Nat.mul_le_mul_left
         simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) r
       _ = (8*s.card) * (2 * ∑ i ∈ s, (r i)^2) := by ring
       _ ≤ (8*s.card)*(9*T) := Nat.mul_le_mul_left _ squares
       _ = _ := by ring

/-- Large sector count uses the two red incidences per triangle; small
sector count uses the discrepancy bound and the square-sum estimate. -/
theorem theorem_one_arithmetic (n p T : ℕ) (inc : n*p ≤ 2*T)
    (small : (p : ℝ) ≤ Real.sqrt n → n^2 ≤ 72*p*T) :
    (n : ℝ) * Real.sqrt n ≤ 72*T := by
  have nonneg : (0 : ℝ) ≤ n := by positivity
  by_cases h : (p : ℝ) ≤ Real.sqrt n
  · have bound : (n : ℝ)^2 ≤ 72*p*T := by exact_mod_cast small h
    have cap : 72*(p : ℝ)*T ≤ 72 * Real.sqrt n * T := by gcongr
    by_cases zero : n=0
    · simp [zero]
    have pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    apply le_of_mul_le_mul_right (a := Real.sqrt (n : ℝ)) _ pos
    calc (n : ℝ) * Real.sqrt n * Real.sqrt n = n^2 := by
           rw [mul_assoc,←sq,Real.sq_sqrt nonneg]; ring
         _ ≤ 72 * Real.sqrt n * T := bound.trans cap
         _ = _ := by ring
  · have a : (n : ℝ)*p ≤ 2*T := by exact_mod_cast inc
    calc (n : ℝ)*Real.sqrt n ≤ n*p := mul_le_mul_of_nonneg_left (le_of_not_ge h) nonneg
         _ ≤ 2*T := a
         _ ≤ _ := by linarith [show 0 ≤ (T : ℝ) by positivity]

end RedBlue
