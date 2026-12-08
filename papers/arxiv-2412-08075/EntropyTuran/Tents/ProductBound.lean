import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EntropyTuran.Tents
open Finset
open scoped BigOperators

/-- Pair each term before the last with the term at the complementary index. -/
theorem sum_before_last (k : ℕ) (y : ℕ → ℝ)
    (superadd : ∀ i j, 0 < i → 0 < j → i+j ≤ k+1 → y i+y j ≤ y (i+j)) :
    2 * (∑ i ∈ range k, y (i+1)) ≤ k * y (k+1) := by
  have pair (i : ℕ) (hi : i ∈ range k) :
      y (i+1) + y ((k-1-i)+1) ≤ y (k+1) := by
    have lt := mem_range.mp hi
    have eq : i+1+((k-1-i)+1) = k+1 := by omega
    simpa only [eq] using superadd (i+1) ((k-1-i)+1) (by omega) (by omega) eq.le
  have summed := sum_le_sum pair
  rw [sum_add_distrib, sum_range_reflect (fun j => y (j+1)) k] at summed
  simpa only [two_mul,sum_const,card_range,nsmul_eq_mul] using summed

theorem weighted_step (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^k*b ≤ ((k*a+b)/(k+1))^(k+1) := by
  let w : Fin 2 → ℝ := ![(k:ℝ), 1]
  let z : Fin 2 → ℝ := ![a,b]
  have hw (i : Fin 2) : 0 ≤ w i := by fin_cases i <;> simp [w]
  have hz (i : Fin 2) : 0 ≤ z i := by fin_cases i <;> simpa [z]
  have am := Real.geom_mean_le_arith_mean univ w z (fun i _ => hw i)
    (by simp [w,Fin.sum_univ_two]; positivity) (fun i _ => hz i)
  simp only [w,z,Fin.sum_univ_two,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Real.rpow_natCast,Real.rpow_one,one_mul] at am
  have p0 : 0 ≤ a^k*b := mul_nonneg (pow_nonneg ha _) hb
  have bound := pow_le_pow_left₀ (Real.rpow_nonneg p0 _) am (k+1)
  rw [← Nat.cast_add_one,Real.rpow_inv_natCast_pow p0 (Nat.succ_ne_zero _)] at bound
  simpa only [Nat.cast_add_one] using bound

/-- Lemma 7.3. A superadditive nonnegative sequence satisfies the sharper
product bound with the sum of the first k integers in the denominator. -/
theorem lemma7_3 (k : ℕ) (y : ℕ → ℝ)
    (nonneg : ∀ i, 0 < i → i ≤ k → 0 ≤ y i)
    (superadd : ∀ i j, 0 < i → 0 < j → i+j ≤ k → y i + y j ≤ y (i+j)) :
    (∏ i ∈ range k, y (i+1)) ≤
      (k.factorial : ℝ) * ((∑ i ∈ range k, y (i+1)) / (k+1).choose 2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    set s := ∑ i ∈ range k, y (i+1)
    let a := s / ((k+1).choose 2 : ℝ)
    let b := y (k+1) / (k+1)
    have s0 : 0 ≤ s := sum_nonneg fun i hi => nonneg _ (by omega) (by have := mem_range.mp hi; omega)
    have a0 : 0 ≤ a := div_nonneg s0 (Nat.cast_nonneg _)
    have last0 := nonneg (k+1) (by omega) le_rfl
    have b0 : 0 ≤ b := div_nonneg last0 (by positivity)
    have pair := sum_before_last k y superadd
    change 2*s ≤ k*y (k+1) at pair
    have kp : (0:ℝ) < k := by exact_mod_cast hk
    have mid : (k*a+b)/(k+1) ≤ (s+y (k+1))/((k+1+1).choose 2 : ℝ) := by
      simp only [a,b,Nat.cast_choose_two,Nat.cast_add_one,add_sub_cancel_right]
      field_simp
      nlinarith
    have ih' := ih (fun i hi h => nonneg i hi (by omega)) (fun i j hi hj h => superadd i j hi hj (by omega))
    have start : (∏ i ∈ range k, y (i+1)) ≤ (k.factorial : ℝ)*a^k := ih'
    rw [prod_range_succ,sum_range_succ]
    change _ ≤ _*((s+y (k+1))/_)^_
    calc
      _ ≤ (k.factorial : ℝ)*a^k * y (k+1) := mul_le_mul_of_nonneg_right start last0
      _ = ((k+1).factorial:ℝ)*(a^k*b) := by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
        dsimp [b]; field_simp
      _ ≤ ((k+1).factorial:ℝ)*((k*a+b)/(k+1))^(k+1) :=
        mul_le_mul_of_nonneg_left (weighted_step k a b a0 b0) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (add_nonneg (mul_nonneg kp.le a0) b0) (by positivity)) mid _) (Nat.cast_nonneg _)

/-- The scalar conclusion of the first proof of Theorem 7.1 after Lemma 7.2. -/
theorem product_of_superadditive {k : ℕ} (hk : 0 < k) (x : ℕ → ℝ)
    (endval : x k = 1) (nonneg : ∀ i, 0 < i → i ≤ k → 0 ≤ x i)
    (superadd : ∀ i j, 0 < i → 0 < j → i+j ≤ k → x i+x j ≤ x (i+j)) :
    (∏ i ∈ range k, x (i+1)) ≤ (k.factorial : ℝ)/(k:ℝ)^k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have bound := lemma7_3 (n+1) x nonneg superadd
  have pair := sum_before_last n x superadd
  rw [endval,mul_one] at pair
  have avg : (∑ i ∈ range (n+1), x (i+1))/((n+1+1).choose 2 : ℝ) ≤ 1/(n+1) := by
    rw [sum_range_succ,endval]
    simp only [Nat.cast_choose_two,Nat.cast_add_one,add_sub_cancel_right]
    field_simp
    linarith
  have avg0 : 0 ≤ (∑ i ∈ range (n+1), x (i+1))/((n+1+1).choose 2 : ℝ) :=
    div_nonneg (sum_nonneg fun i hi => nonneg _ (by omega) (mem_range.mp hi)) (Nat.cast_nonneg _)
  apply bound.trans
  calc
    _ ≤ ((n+1).factorial:ℝ)*(1/(n+1))^(n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ avg0 avg _) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [Nat.succ_eq_add_one,Nat.cast_add_one,div_eq_mul_inv,one_mul,inv_pow]

end EntropyTuran.Tents
