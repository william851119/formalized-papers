import Spread.Restrictions
import Kakeya.Along
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity

namespace Spread
open MvPolynomial Kakeya
noncomputable section
variable {F : Type*} [Field F] {s : ℕ}

/-- Definition 4.2 in coordinates with first direction coordinate one. A real
threshold is met exactly when the integral multiplicity is at least its ceiling. -/
def JointOrder (u : ℕ) (v γ : ℝ) (a b : Fin s → F) (t : F) (f : Poly (Fin (s+1)) F) : Prop :=
  ∀ i : Exponent s, i.degree < u →
    (Polynomial.X - Polynomial.C t)^⌈v - i.degree / γ⌉₊ ∣
      lineRestriction (Fin.cons 0 a) (Fin.cons 1 b) (hasse (i.cons 0) f)

private theorem horizontal_hasse_X_mul (g : Poly (Fin (s+1)) F) (i : Exponent s) :
    hasse (i.cons 0) (X 0 * g) = X 0 * hasse (i.cons 0) g := by
  change coeff (i.cons 0) (expansion (X 0 * g)) = _
  rw [map_mul]
  have h : (expansion (X 0) : Poly (Fin (s+1)) (Poly (Fin (s+1)) F)) = C (X 0) + X 0 := by
    simp [expansion]
  rw [h, add_mul, coeff_add, coeff_C_mul, coeff_X_mul']
  simp [Finsupp.mem_support_iff, hasse]

/-- Dividing by the distinguished coordinate preserves all the line conditions away from its zero plane. -/
theorem jointOrder_cancel_X (u : ℕ) (v γ : ℝ) (a b : Fin s → F) (t : F) (ht : t ≠ 0)
    (f : Poly (Fin (s+1)) F) (h : JointOrder u v γ a b t (X 0 * f)) : JointOrder u v γ a b t f := by
  intro i hi
  have dvd := h i hi
  rw [horizontal_hasse_X_mul, map_mul] at dvd
  have lineX : lineRestriction (Fin.cons 0 a) (Fin.cons 1 b) (X 0) = Polynomial.X := by simp [lineRestriction]
  rw [lineX] at dvd
  have cop : IsCoprime (Polynomial.X - Polynomial.C t) Polynomial.X := by
    simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := t) (b := 0) (by simpa using ht.isUnit)
  exact cop.pow_left.dvd_of_dvd_mul_left dvd

/-- The degree comparison in Lemma 4.3 makes each horizontal derivative vanish
identically on the selected line. Each of its distinct marked points is counted once. -/
theorem horizontal_line_zero (u : ℕ) (v : ℝ) (a b : Fin s → F) (T : Finset F)
    (hT : 0 < T.card) (f : Poly (Fin (s+1)) F) (degree : (f.totalDegree : ℝ) < T.card * v)
    (along : ∀ t ∈ T, JointOrder u v T.card a b t f) (i : Exponent s) (hi : i.degree < u) :
    lineRestriction (Fin.cons 0 a) (Fin.cons 1 b) (hasse (i.cons 0) f) = 0 := by
  by_cases large : f.totalDegree < i.degree
  · rw [hasse_eq_zero_of_totalDegree_lt _ _ (by simpa [degree_cons] using large), map_zero]
  apply line_zero_of_orders _ _ _ T (fun _ ↦ ⌈v - i.degree / (T.card : ℝ)⌉₊) (fun t ht ↦ along t ht i hi)
  simp only [Finset.sum_const, nsmul_eq_mul]
  apply lt_of_le_of_lt (hasse_totalDegree_le ..)
  rw [degree_cons, zero_add]
  have cd : 0 < (T.card : ℝ) := by exact_mod_cast hT
  have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (v - i.degree / (T.card : ℝ))) cd.le
  rw [mul_sub, mul_comm (T.card : ℝ) (_ / _), div_mul_cancel₀ _ cd.ne'] at h
  have result : (f.totalDegree : ℝ) - i.degree < T.card * (⌈v - i.degree / (T.card : ℝ)⌉₊ : ℝ) := by linarith
  rw [← Nat.cast_sub (le_of_not_gt large), ← Nat.cast_mul] at result
  exact_mod_cast result

end
end Spread
