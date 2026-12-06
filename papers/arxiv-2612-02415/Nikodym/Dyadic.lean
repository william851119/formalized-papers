import Nikodym.MixedDigits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The floored dyadic schedule in the higher-dimensional construction. -/

open scoped BigOperators
namespace Nikodym

/-- With zero-based indices, the exponent 2^(i-d) is 2^i/2^k. -/
noncomputable def digitExponent {k : ℕ} (i : Fin k) : ℝ := 2^i.val / 2^k

noncomputable def dyadicRadix (T : ℝ) {k : ℕ} (i : Fin k) : ℕ := ⌊T^digitExponent i⌋₊

private theorem exponent_castSucc {k : ℕ} (i : Fin k) :
    digitExponent i.castSucc = digitExponent i / 2 := by simp [digitExponent, pow_succ]; ring

private theorem exponent_last (k : ℕ) : digitExponent (Fin.last k) = 1/2 := by
  simp only [digitExponent, Fin.val_last, pow_succ]
  field_simp

theorem sum_digitExponent (k : ℕ) : ∑ i : Fin k, digitExponent i = 1 - (1/(2:ℝ))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, exponent_last]
    simp only [exponent_castSucc, div_eq_mul_inv, ← Finset.sum_mul, ih, pow_succ]
    ring

/-- The squared leading radix times every later radix has total exponent one. -/
theorem digitExponent_tail (k : ℕ) (i : Fin k) :
    digitExponent i + (digitExponent i + ∑ j : Fin k, if i < j then digitExponent j else 0) = 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun t ↦ ?_) i
    · simp [exponent_last, fun j : Fin (k+1) ↦ not_lt.mpr (Fin.le_last j)]
      norm_num
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_last, if_true, exponent_last, exponent_castSucc,
        Fin.castSucc_lt_castSucc_iff]
      have eq (j : Fin k) : (if t < j then digitExponent j / 2 else 0) =
          (if t < j then digitExponent j else 0)/2 := by split <;> simp
      simp only [eq]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      linarith [ih t]

theorem dyadicRadix_mono (T : ℝ) (hT : 1 ≤ T) (k : ℕ) : Monotone (dyadicRadix T (k:=k)) := by
  intro i j hij
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le hT
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by positivity)

theorem dyadicRadix_large (T : ℝ) (k : ℕ) (hT : (2:ℝ)^(2^k : ℕ) ≤ T) (i : Fin k) :
    2 ≤ dyadicRadix T i := by
  have hT' : 1 ≤ T := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hT
  have pos : 0 ≤ 1/(2:ℝ)^k := by positivity
  have lb : (2:ℝ) ≤ T^(1/(2:ℝ)^k) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(2^k : ℕ)) hT pos)
    rw [← Real.rpow_natCast_mul (by norm_num), Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity), Real.rpow_one]
  apply Nat.le_floor
  push_cast
  apply lb.trans (Real.rpow_le_rpow_of_exponent_le hT' _)
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

theorem dyadicRadix_cap (T : ℝ) (hT : 0 < T) {k : ℕ} (i : Fin k) :
    (dyadicRadix T i:ℝ) * (dyadicRadix T i * digitWeight (dyadicRadix T) i : ℕ) ≤ T := by
  let r : Fin k → ℕ := dyadicRadix T
  have floorBound (j : Fin k) : (r j:ℝ) ≤ T^digitExponent j := Nat.floor_le (Real.rpow_nonneg hT.le _)
  have weightBound : (digitWeight r i : ℝ) ≤ T ^ (∑ j : Fin k, if i < j then digitExponent j else 0) := by
    rw [digitWeight, Nat.cast_prod, Real.rpow_sum_of_pos hT]
    apply Finset.prod_le_prod
    · intro j _; positivity
    · intro j _
      by_cases hij : i < j <;> simp [hij, floorBound]
  change (r i:ℝ) * (r i * digitWeight r i : ℕ) ≤ T
  push_cast
  apply (mul_le_mul (floorBound i) (mul_le_mul (floorBound i) weightBound (by positivity)
    (Real.rpow_nonneg hT.le _)) (by positivity) (Real.rpow_nonneg hT.le _)).trans_eq
  rw [← Real.rpow_add hT, ← Real.rpow_add hT, digitExponent_tail, Real.rpow_one]

/-- The floors cost at most a factor of two for each of k digits. -/
theorem dyadicRadix_product_lower (T : ℝ) (k : ℕ) (hT : 1 ≤ T) :
    T^(1 - (1/(2:ℝ))^k) / 2^k ≤ ∏ i : Fin k, (dyadicRadix T i : ℝ) := by
  have Tpos : 0 < T := by linarith
  have lower (i : Fin k) : T^digitExponent i / 2 ≤ (dyadicRadix T i : ℝ) := by
    have h1 : 1 ≤ T^digitExponent i := Real.one_le_rpow hT (by unfold digitExponent; positivity)
    have h1' : (1:ℝ) ≤ (dyadicRadix T i : ℝ) := by
      exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using h1) : 1 ≤ dyadicRadix T i)
    have hfloor := Nat.lt_floor_add_one (T^digitExponent i)
    change (T^digitExponent i)/2 ≤ (⌊T^digitExponent i⌋₊:ℝ)
    change (1:ℝ) ≤ (⌊T^digitExponent i⌋₊:ℝ) at h1'
    linarith
  rw [← sum_digitExponent, Real.rpow_sum_of_pos Tpos, ← show (∏ _i : Fin k, (2:ℝ)) = 2^k by simp,
    ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ lower i)

end Nikodym
