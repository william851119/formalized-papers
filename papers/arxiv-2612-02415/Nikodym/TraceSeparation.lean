import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The leading-term trace estimate in the higher-dimensional construction of §3. -/

open scoped BigOperators
namespace Nikodym

variable {R : Type*} [CommRing R] {h : ℕ}

/-- Sum over the real embeddings of the order. -/
def traceEval (σ : Fin h → R →+* ℝ) (x : R) : ℝ := ∑ i, σ i x

@[simp] theorem traceEval_add (σ : Fin h → R →+* ℝ) (x y : R) :
    traceEval σ (x+y) = traceEval σ x + traceEval σ y := by simp [traceEval, Finset.sum_add_distrib]

@[simp] theorem traceEval_sub (σ : Fin h → R →+* ℝ) (x y : R) :
    traceEval σ (x-y) = traceEval σ x - traceEval σ y := by simp [traceEval, Finset.sum_sub_distrib]

@[simp] theorem traceEval_nsmul (σ : Fin h → R →+* ℝ) (n : ℕ) (x : R) :
    traceEval σ (n • x) = n • traceEval σ x := by simp [traceEval, nsmul_eq_mul, Finset.mul_sum]

/-- The trace identity after subtracting all equal leading digits and the slope contribution. -/
theorem leading_trace_identity (σ : Fin h → R →+* ℝ) (D : ℕ) (x x' pre v v' τ τ' : R)
    (hx : x = pre + D • v + τ) (hx' : x' = pre + D • v' + τ')
    (hsphere : traceEval σ (x'^2) = traceEval σ (x^2)) (hpre : traceEval σ (pre * (x'-x)) = 0)
    (hslope : traceEval σ (v * (x'-x)) = 0) :
    traceEval σ ((D • (v'-v) + τ' - τ) * (D • (v'-v) + τ' + τ)) = 0 := by
  have id : (D • (v'-v) + τ' - τ) * (D • (v'-v) + τ' + τ) =
      x'^2 - x^2 - (2 • (pre * (x'-x)) + (2*D) • (v * (x'-x))) := by
    rw [hx,hx']
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [id, traceEval_sub, traceEval_sub, traceEval_add, traceEval_nsmul, traceEval_nsmul, hsphere, hpre, hslope]
  simp

/-- The real estimate for the difference from the leading square, at one embedding. -/
theorem leading_term_error (D u t t' B : ℝ) (ht : |t| ≤ B) (ht' : |t'| ≤ B) :
    |(D*u+t'-t)*(D*u+t'+t) - D^2*u^2| ≤ (1/2 : ℝ)*D^2*u^2 + 5*B^2 := by
  have t2 : t^2 ≤ B^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have t2' : t'^2 ≤ B^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t') ht' 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (D*u-2*t'), sq_nonneg (D*u+2*t'), sq_nonneg t, sq_nonneg t']

/-- Vanishing of the product trace and the tail bounds force the paper's
explicit estimate tr(δ²) ≤ 5/(8h). -/
theorem tail_trace_bound (σ : Fin h → R →+* ℝ) (hh : 0 < h) (D : ℕ) (hD : 0 < D) (δ τ τ' : R)
    (ht : ∀ i, |σ i τ| ≤ (D : ℝ)/(4*h)) (ht' : ∀ i, |σ i τ'| ≤ (D : ℝ)/(4*h))
    (hz : traceEval σ ((D • δ + τ' - τ) * (D • δ + τ' + τ)) = 0) :
    traceEval σ (δ^2) ≤ 5 / (8*(h:ℝ)) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let P := (D • δ + τ' - τ) * (D • δ + τ' + τ)
  have per (i : Fin h) : ((D : ℝ)^2/2) * σ i (δ^2) ≤ σ i P + 5*((D:ℝ)/(4*h))^2 := by
    have e := (abs_le.mp (leading_term_error D (σ i δ) (σ i τ) (σ i τ') _ (ht i) (ht' i))).1
    simp only [P, map_mul, map_add, map_sub, nsmul_eq_mul, map_natCast, map_pow]
    linarith only [e]
  have add := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ per i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, show (∑ i, σ i P) = 0 from hz, zero_add] at add
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at add
  have scale : (h : ℝ) * (5*((D:ℝ)/(4*h))^2) = ((D:ℝ)^2/2)*(5/(8*h)) := by
    field_simp
    ring
  rw [scale] at add
  exact (mul_le_mul_iff_of_pos_left (show 0 < (D:ℝ)^2/2 by positivity)).mp add

/-- Positivity and integrality of the trace of a nonzero square rule out a leading digit discrepancy. -/
theorem trace_separation (σ : Fin h → R →+* ℝ) (hh : 0 < h) (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (D : ℕ) (hD : 0 < D) (δ τ τ' : R)
    (ht : ∀ i, |σ i τ| ≤ (D:ℝ)/(4*h)) (ht' : ∀ i, |σ i τ'| ≤ (D:ℝ)/(4*h))
    (hz : traceEval σ ((D • δ + τ' - τ) * (D • δ + τ' + τ)) = 0) : δ = 0 := by
  by_contra hn
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hs := square δ hn
  have hb := tail_trace_bound σ hh D hD δ τ τ' ht ht' hz
  have lt : (5:ℝ)/(8*h) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

end Nikodym
