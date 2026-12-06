import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The density polynomials in the induction for Proposition 11.
The evaluation parameter is the reciprocal of the field order. -/

namespace Kakeya
open Polynomial
noncomputable section

def almostEnvelope (n : ℕ) : Polynomial ℝ := C ((1/2 : ℝ)^n) * (1+X)^n

def oddEnvelope : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => almostEnvelope (n+1) + X * ((1-almostEnvelope (n+1))*oddEnvelope n)

theorem almostEnvelope_eval (n : ℕ) (x : ℝ) :
    (almostEnvelope n).eval x = ((1+x)/2)^n := by
  simp [almostEnvelope,div_eq_mul_inv,mul_pow,mul_comm]

theorem almostEnvelope_bounds (n : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ (almostEnvelope n).eval x ∧ (almostEnvelope n).eval x ≤ 1 := by
  rw [almostEnvelope_eval]
  exact ⟨by positivity,pow_le_one₀ (by linarith) (by linarith)⟩

theorem oddEnvelope_bounds (n : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 ≤ (oddEnvelope n).eval x ∧ (oddEnvelope n).eval x ≤ 1 := by
  induction n with
  | zero => simp [oddEnvelope]
  | succ n ih =>
    have ha := almostEnvelope_bounds (n+1) h₀ h₁
    simp only [oddEnvelope, eval_add, eval_mul, eval_sub, eval_one, eval_X]
    constructor
    · exact add_nonneg ha.1 (mul_nonneg h₀ (mul_nonneg (sub_nonneg.mpr ha.2) ih.1))
    · have h := mul_le_mul_of_nonneg_left (mul_le_one₀ h₁ ih.1 ih.2) (sub_nonneg.mpr ha.2)
      nlinarith

@[simp] theorem almostEnvelope_coeff_zero (n : ℕ) : (almostEnvelope n).coeff 0 = (1/2:ℝ)^n := by
  simp [almostEnvelope, coeff_one_add_X_pow]

@[simp] theorem almostEnvelope_coeff_one (n : ℕ) : (almostEnvelope n).coeff 1 = (1/2:ℝ)^n*n := by
  simp [almostEnvelope, coeff_one_add_X_pow]

@[simp] theorem oddEnvelope_coeff_zero (n : ℕ) : (oddEnvelope n).coeff 0 = (1/2:ℝ)^n := by
  cases n <;> simp [oddEnvelope]

theorem oddEnvelope_coeff_one (n : ℕ) :
    (oddEnvelope n).coeff 1 = (1/2:ℝ)^n*(n+2-2*(1/2:ℝ)^n) := by
  cases n with
  | zero => norm_num [oddEnvelope,coeff_one]
  | succ n =>
    simp only [oddEnvelope, coeff_add, coeff_X_mul, mul_coeff_zero, coeff_sub, coeff_one_zero,
      almostEnvelope_coeff_zero, almostEnvelope_coeff_one, oddEnvelope_coeff_zero, pow_succ,
      Nat.cast_succ]
    ring

/-- Uniform Taylor error on the entire interval of reciprocal field sizes. -/
theorem polynomial_first_order (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → x ≤ 1 →
      |P.eval x - (P.coeff 0 + P.coeff 1*x)| ≤ C*x^2 := by
  let R := P.divX.divX
  have hb := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image (f:=fun x : ℝ ↦ |R.eval x|)
    R.continuous.abs.continuousOn
  obtain ⟨c,hc⟩ := hb
  refine ⟨max 0 c, le_max_left .., fun x h₀ h₁ ↦ ?_⟩
  have h := hc (Set.mem_image_of_mem _ (show x ∈ Set.Icc 0 1 from ⟨h₀,h₁⟩))
  have e₁ := congrArg (Polynomial.eval x) (X_mul_divX_add P)
  have e₂ := congrArg (Polynomial.eval x) (X_mul_divX_add P.divX)
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_divX,zero_add] at e₁ e₂
  rw [← e₁,← e₂,show x*(x*P.divX.divX.eval x + P.coeff 1)+P.coeff 0 -
    (P.coeff 0 + P.coeff 1*x) = R.eval x*x^2 by dsimp [R]; ring,abs_mul,
    abs_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_right 0 c)) (sq_nonneg x)

end
end Kakeya
