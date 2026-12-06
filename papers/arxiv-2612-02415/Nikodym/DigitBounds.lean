import Nikodym.MixedDigits
import Nikodym.TraceSeparation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Bounds on the mixed-radix prefix and tail at the first differing coordinate. -/

open scoped BigOperators
namespace Nikodym

variable {R : Type*} [CommRing R] {k h : ℕ}

theorem digitWeight_pos (rad : Fin k → ℕ) (hr : ∀ i, 0 < rad i) (i : Fin k) :
    0 < digitWeight rad i := by
  apply Finset.prod_pos
  intro j _
  split <;> first | exact hr _ | decide

private theorem inclusive_weight (rad : Fin k → ℕ) (j : Fin k) :
    rad j * digitWeight rad j = ∏ t : Fin k, if j ≤ t then rad t else 1 := by
  classical
  rw [digitWeight, ← Fintype.prod_ite_eq' j rad, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rcases lt_trichotomy j t with hl | he | hg
  · simp [hl.le, hl, hl.ne']
  · subst t; simp
  · simp [hg.not_ge, hg.not_gt, hg.ne]

theorem inclusive_weight_le (rad : Fin k → ℕ) (hr : ∀ j, 0 < rad j) {i j : Fin k} (ij : i ≤ j) :
    rad j * digitWeight rad j ≤ rad i * digitWeight rad i := by
  rw [inclusive_weight, inclusive_weight]
  apply Finset.prod_le_prod'
  intro t _
  by_cases hj : j ≤ t
  · simp [hj, ij.trans hj]
  · simp only [if_neg hj]
    split <;> first | exact hr _ | exact le_rfl

theorem inclusive_weight_le_tail (rad : Fin k → ℕ) (hr : ∀ j, 0 < rad j) {i j : Fin k} (ij : i < j) :
    rad j * digitWeight rad j ≤ digitWeight rad i := by
  rw [inclusive_weight, digitWeight]
  apply Finset.prod_le_prod'
  intro t _
  by_cases hj : j ≤ t
  · simp [hj, ij.trans_le hj]
  · simp only [if_neg hj]
    split <;> first | exact hr _ | exact le_rfl

/-- Restrict a digit sum to the indices satisfying a predicate. -/
def digitPart (rad : Fin k → ℕ) (w : Fin k → R) (p : Fin k → Prop) [DecidablePred p] : R :=
  ∑ j, if p j then digitWeight rad j • w j else 0

theorem digitMap_split_before (rad : Fin k → ℕ) (w : Fin k → R) (i : Fin k) :
    digitMap rad w = digitPart rad w (· < i) + digitPart rad w (i ≤ ·) := by
  rw [digitMap, digitPart, digitPart, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < i <;> simp [not_lt.mp, *]

theorem digitMap_split_at (rad : Fin k → ℕ) (w : Fin k → R) (i : Fin k) :
    digitMap rad w = digitPart rad w (· < i) + digitWeight rad i • w i + digitPart rad w (i < ·) := by
  classical
  conv_rhs => rw [← Fintype.sum_ite_eq' i (fun j => digitWeight rad j • w j)]
  rw [digitMap, digitPart, digitPart, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with hl|he|hg
  · simp [hl, hl.ne, hl.asymm]
  · subst j; simp
  · simp [hg, hg.ne', hg.asymm]

theorem prefix_eq_of_eq_before (rad : Fin k → ℕ) (w w' : Fin k → R) (i : Fin k)
    (same : ∀ j < i, w j = w' j) :
    digitPart rad w (· < i) = digitPart rad w' (· < i) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < i <;> simp [*]

/-- A whole suffix is bounded by the largest place value of an included digit. -/
theorem digitPart_bound (σ : R →+* ℝ) (rad : Fin k → ℕ) (w : Fin k → R)
    (hh : 0 < h) (bound : ∀ j, |σ (w j)| ≤ (rad j : ℝ)/(4*((k:ℝ)+1)*h))
    (p : Fin k → Prop) [DecidablePred p] (L : ℕ)
    (support : ∀ j, p j → rad j * digitWeight rad j ≤ L) :
    |σ (digitPart rad w p)| ≤ (L:ℝ)/(4*h) := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have denom : 0 < 4*((k:ℝ)+1)*h := by positivity
  rw [digitPart, map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin k, (L:ℝ)/(4*((k:ℝ)+1)*h) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : p j
      · simp only [if_pos hj, nsmul_eq_mul, map_mul, map_natCast, abs_mul, Nat.abs_cast]
        apply (mul_le_mul_of_nonneg_left (bound j) (Nat.cast_nonneg _)).trans
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ denom.le
        exact_mod_cast (Nat.mul_comm _ _ ▸ support j hj : digitWeight rad j * rad j ≤ L)
      · simp [hj, div_nonneg, denom.le]
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_le_div_iff₀ denom (by positivity)]
      nlinarith [show 0 ≤ (L:ℝ)*(h:ℝ) by positivity]

theorem delta_conjugate_bound (σ : R →+* ℝ) (rad : Fin k → ℕ) (hr : ∀ j, 0 < rad j)
    (w w' : Fin k → R) (hh : 0 < h) (i : Fin k) (same : ∀ j < i, w j = w' j)
    (hw : ∀ j, |σ (w j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h))
    (hw' : ∀ j, |σ (w' j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h)) :
    |σ (digitMap rad w' - digitMap rad w)| ≤ ((rad i * digitWeight rad i : ℕ):ℝ)/(2*h) := by
  rw [digitMap_split_before _ w i, digitMap_split_before _ w' i, prefix_eq_of_eq_before _ _ _ _ same,
    add_sub_add_left_eq_sub, map_sub]
  have B := digitPart_bound σ rad w hh hw (i ≤ ·) _ (fun j hj ↦ inclusive_weight_le rad hr hj)
  have B' := digitPart_bound σ rad w' hh hw' (i ≤ ·) _ (fun j hj ↦ inclusive_weight_le rad hr hj)
  have est := (abs_sub _ _).trans (add_le_add B' B)
  apply est.trans_eq
  ring

end Nikodym
