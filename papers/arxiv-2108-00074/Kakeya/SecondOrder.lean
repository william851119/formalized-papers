import Kakeya.OddEnvelope
import Mathlib.Tactic.FieldSimp

/-! The first correction terms in §4 for the odd example and the lower bound. -/

namespace Kakeya
open Polynomial
noncomputable section

private def denominator (n : ℕ) : Polynomial ℝ := (1 - X*C (1/2:ℝ))^n

private theorem denominator_coeffs (n : ℕ) : (denominator n).coeff 0 = 1 ∧
    (denominator n).coeff 1 = -(n:ℝ)/2 := by
  induction n with
  | zero => simp [denominator,coeff_one]
  | succ n ih =>
    change _ ∧ _
    rw [show denominator (n+1) = denominator n * (1-X*C (1/2:ℝ)) from pow_succ ..]
    simp [mul_coeff_one,ih.1,ih.2,coeff_one]
    ring

theorem lower_density_first_order (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |1/(2-x)^n - (1/2:ℝ)^n*(1+n*x/2)| ≤ C*x^2 := by
  let P := denominator n * (1 + X*Polynomial.C ((n:ℝ)/2))
  obtain ⟨c,hc,hP⟩ := polynomial_first_order P
  refine ⟨c,hc,fun x hx hx1 ↦ ?_⟩
  have hd := denominator_coeffs n
  have h₀ : P.coeff 0 = 1 := by simp [P,hd.1]
  have h₁ : P.coeff 1 = 0 := by simp [P,mul_coeff_one,hd.1,hd.2,coeff_one]; ring
  set D := (1-x/2)^n
  have de : P.eval x = D*(1+n*x/2) := by simp [P,denominator,D]; ring
  have herr := hP x hx hx1
  rw [de,h₀,h₁,zero_mul,add_zero,abs_sub_comm] at herr
  have hs : (1/2:ℝ)^n ≤ D := pow_le_pow_left₀ (by norm_num) (by linarith) n
  have hd0 : 0 < D := lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ)<1/2) _) hs
  have inv : 1/(2-x)^n = (1/2:ℝ)^n/D := by
    rw [show 2-x = 2*(1-x/2) by ring, mul_pow, div_pow]
    dsimp [D]
    field_simp
    simp
  have id : 1/(2-x)^n-(1/2:ℝ)^n*(1+n*x/2) =
      ((1/2:ℝ)^n/D)*(1-D*(1+n*x/2)) := by rw [inv]; field_simp
  rw [id,abs_mul,abs_of_nonneg (div_nonneg (by positivity) hd0.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hd0).mpr hs)).trans herr

theorem odd_almost_first_order (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |((1+x)/2)^n - (1/2:ℝ)^n*(1+n*x)| ≤ C*x^2 := by
  obtain ⟨c,hc,h⟩ := polynomial_first_order (almostEnvelope n)
  refine ⟨c,hc,fun x hx h1 ↦ ?_⟩
  have H := h x hx h1
  simpa only [almostEnvelope_eval,almostEnvelope_coeff_zero,almostEnvelope_coeff_one,
    mul_add,mul_one,←mul_assoc] using H

end
end Kakeya
