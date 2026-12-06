import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nikodym

/-- The exponent r−2^(1−r) of the matching upper bound. -/
noncomputable def upperExponent (r : ℕ) : ℝ := r - 2*(1/2 : ℝ)^r

theorem upperExponent_succ (r : ℕ) : upperExponent (r+1) = (r:ℝ)+1-(1/2:ℝ)^r := by
  simp [upperExponent,pow_succ]
  ring

/-- The component estimate and the degree of the cut give the new bound after
multiplication and taking the positive square root. -/
theorem matching_square_estimate (r : ℕ) (q C e degree count : ℝ)
    (hq : 0 < q) (hC : 0 ≤ C) (he : 0 ≤ e) (hc : 0 ≤ count)
    (parts : count ≤ C*q^upperExponent r*(degree*e))
    (cut : degree*count ≤ C*e*q^(r+2)) :
    count ≤ C*q^upperExponent (r+1)*e := by
  have powers : q^upperExponent r * q^(r+2) = (q^upperExponent (r+1))^2 := by
    rw [← Real.rpow_natCast q (r+2),← Real.rpow_add hq,← Real.rpow_mul_natCast hq.le]
    congr 1
    rw [upperExponent_succ,upperExponent]
    push_cast
    ring
  have sq : count^2 ≤ (C*q^upperExponent (r+1)*e)^2 := by
    calc
      count^2 ≤ C*q^upperExponent r*(degree*e)*count := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right parts hc
      _ = C*q^upperExponent r*e*(degree*count) := by ring
      _ ≤ C*q^upperExponent r*e*(C*e*q^(r+2)) := mul_le_mul_of_nonneg_left cut (by positivity)
      _ = C^2*e^2*(q^upperExponent r*q^(r+2)) := by ring
      _ = _ := by rw [powers]; ring
  exact (sq_le_sq₀ hc (by positivity)).mp sq

end Nikodym
