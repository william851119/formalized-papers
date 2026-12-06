import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform finite product estimate used for the parallel-flat construction in §2.1. -/

namespace AffineStats

open scoped BigOperators

/-- The linear approximation to the product has nonnegative error at most half the
square of the sum. The constant works for every finite family. -/
theorem finite_product_remainder {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ (∏ i ∈ s, (1 - x i)) - (1 - ∑ i ∈ s, x i) ∧
    (∏ i ∈ s, (1 - x i)) - (1 - ∑ i ∈ s, x i) ≤ (∑ i ∈ s, x i)^2 / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxp := hx a (Finset.mem_insert_self _ _)
    have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 :=
      fun i hi => hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨hlo, hhi⟩ := ih hxs
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => (hxs i hi).1
    let e := (∏ i ∈ s, (1 - x i)) - (1 - ∑ i ∈ s, x i)
    have err :
        (1 - x a) * (∏ i ∈ s, (1 - x i)) - (1 - (x a + ∑ i ∈ s, x i)) =
          (1 - x a) * e + x a * (∑ i ∈ s, x i) := by unfold e; ring
    rw [Finset.prod_insert ha, Finset.sum_insert ha, err]
    have hscaled : (1 - x a) * e ≤ e :=
      mul_le_of_le_one_left hlo (by linarith [hxp.1])
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hxp.2) hlo) (mul_nonneg hxp.1 hsum),
      by change e ≤ _ at hhi; nlinarith [sq_nonneg (x a)]⟩

/-- The geometric sum over the exact index interval in Proposition 1.1. -/
theorem dyadic_sum_Ioc {k d : ℕ} (h : k ≤ d) :
    (∑ i ∈ Finset.Ioc k d, (1 / 2 : ℝ)^i) = (1 / 2 : ℝ)^k - (1 / 2 : ℝ)^d := by
  induction d, h using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    have step : Finset.Ioc k (d + 1) = insert (d + 1) (Finset.Ioc k d) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [step, Finset.sum_insert (by simp), ih, pow_succ]
    ring

/-- Uniform dyadic specialization of the last display in §2.1. The explicit
constant 1/2 is valid for all k ≤ d, including the empty product at k = d. -/
theorem dyadic_product_error {k d : ℕ} (h : k ≤ d) :
    |(∏ i ∈ Finset.Ioc k d, (1 - (1 / 2 : ℝ)^i)) -
      (1 - (1 - (1 / 2 : ℝ)^(d-k)) * (1 / 2 : ℝ)^k)| ≤ (1 / 2 : ℝ)^(2*k) / 2 := by
  have split : (1 - (1 / 2 : ℝ)^(d-k)) * (1 / 2 : ℝ)^k =
      (1 / 2 : ℝ)^k - (1 / 2 : ℝ)^d := by
    rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel h]
  have hrem := finite_product_remainder (Finset.Ioc k d) (fun i => (1 / 2 : ℝ)^i)
    (fun i _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
  rw [dyadic_sum_Ioc h] at hrem
  rw [split, abs_of_nonneg hrem.1]
  have hsum : 0 ≤ (1 / 2 : ℝ)^k - (1 / 2 : ℝ)^d := by
    rw [← dyadic_sum_Ioc h]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hpow : (1 / 2 : ℝ)^(2*k) = ((1 / 2 : ℝ)^k)^2 := by rw [Nat.mul_comm, pow_mul]
  rw [hpow]
  apply hrem.2.trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum (sub_le_self _ (by positivity)) 2) (by norm_num)

end AffineStats
