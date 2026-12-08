import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GraphPolyNormal
open Finset Complex
noncomputable section

/-- Characteristic function of a centered Bernoulli variable. -/
def bernoulliFactor (b t : ℝ) : ℂ :=
  (1-b : ℝ) * exp (((-b*t : ℝ) : ℂ)*I) + b * exp ((((1-b)*t : ℝ) : ℂ)*I)

def bernoulliVar (b : ℝ) := b*(1-b)

theorem norm_bernoulliFactor (b t : ℝ) (hb : 0≤b) (hb' : b≤1) :
    ‖bernoulliFactor b t‖ ≤ 1 := by
  apply (norm_add_le ..).trans
  rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr hb'),mul_one]
  linarith

private def quadratic (a : ℝ) : ℂ := 1+(a:ℂ)*I-(a:ℂ)^2/2

private theorem exp_quadratic (a : ℝ) (small : |a|≤1) :
    ‖exp ((a:ℂ)*I)-quadratic a‖ ≤ |a|^3 := by
  have norm : ‖(a:ℂ)*I‖=|a| := by simp [Real.norm_eq_abs]
  have h := Complex.exp_bound (x:=(a:ℂ)*I) (by rwa [norm]) (n:=3) (by decide)
  rw [norm] at h
  have poly : (∑ m ∈ range 3, ((a:ℂ)*I)^m/m.factorial) = quadratic a := by
    simp [sum_range_succ,quadratic,Nat.factorial_succ,mul_pow,Complex.I_sq]
    ring
  rw [poly] at h
  refine h.trans ?_
  norm_num [Nat.factorial]
  nlinarith [pow_nonneg (abs_nonneg a) 3]

/-- The remainder retains a factor of the variance, even for very biased bits. -/
theorem bernoulli_taylor (b t : ℝ) (low : 0≤b) (high : b≤1) (small : |t|≤1) :
    ‖bernoulliFactor b t - (1-((bernoulliVar b*t^2/2 : ℝ):ℂ))‖ ≤
      bernoulliVar b*|t|^3 := by
  have comp : 0≤1-b := sub_nonneg.mpr high
  have mx : abs (-b*t) = b*|t| := by simp [abs_mul,abs_of_nonneg low]
  have my : |(1-b)*t| = (1-b)*|t| := by rw [abs_mul,abs_of_nonneg comp]
  have x := exp_quadratic (-b*t) (by rw [mx]; exact mul_le_one₀ high (abs_nonneg _) small)
  have y := exp_quadratic ((1-b)*t) (by rw [my]; exact mul_le_one₀ (by linarith) (abs_nonneg _) small)
  rw [mx] at x
  rw [my] at y
  have rewriteFactor : bernoulliFactor b t - (1-((bernoulliVar b*t^2/2 : ℝ):ℂ)) =
      (1-b : ℝ)*(exp (((-b*t : ℝ):ℂ)*I)-quadratic (-b*t)) +
      b*(exp (((((1-b)*t) : ℝ):ℂ)*I)-quadratic ((1-b)*t)) := by
    unfold bernoulliFactor bernoulliVar quadratic
    push_cast
    ring
  rw [rewriteFactor]
  apply (norm_add_le ..).trans
  rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg comp,abs_of_nonneg low]
  apply (add_le_add (mul_le_mul_of_nonneg_left x comp) (mul_le_mul_of_nonneg_left y low)).trans
  have b3 : b^3≤b^2 := pow_le_pow_of_le_one low high (by decide)
  have c3 : (1-b)^3≤(1-b)^2 := pow_le_pow_of_le_one comp (by linarith) (by decide)
  calc
    _ = ((1-b)*b^3+b*(1-b)^3)*|t|^3 := by ring
    _ ≤ ((1-b)*b^2+b*(1-b)^2)*|t|^3 := by
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left b3 comp) (mul_le_mul_of_nonneg_left c3 low))
        (pow_nonneg (abs_nonneg t) _)
    _ = _ := by unfold bernoulliVar; ring

end
end GraphPolyNormal
