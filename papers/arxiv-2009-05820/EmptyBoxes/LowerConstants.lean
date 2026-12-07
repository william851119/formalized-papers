import EmptyBoxes.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace EmptyBoxes
open Real
noncomputable section

/-- The two decimal parameters at the end of Section 2, checked with
a Taylor upper bound so the strict admissibility margin is preserved. -/
theorem planar_parameters :
    (3.69513:ℝ)-0.101622 < log (3.69513/0.101622) ∧
    (1.50476:ℝ) ≤ 3.69513*exp (-(3.69513-0.101622)/4) := by
  have q : exp 0.898377 ≤ 2.455615 := by
    refine (exp_bound' (x:=0.898377) (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  constructor
  · apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    rw [show (3.69513:ℝ)-0.101622=(4:ℕ)*0.898377 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le q 4).trans_lt (by norm_num)
  · rw [show (-(3.69513-0.101622)/4:ℝ) = -0.898377 by norm_num,exp_neg,←div_eq_mul_inv,
      le_div_iff₀ (exp_pos _)]
    linarith

/-- The general-dimensional parameter choice in Theorem 3. -/
theorem improved_parameters {d : ℕ} (hd : 0<d) :
    let R : ℝ := 2*d
    let T := R*exp (-R)
    0<T ∧ T<R ∧ R-T<log (R/T) ∧
      R/exp 1*(1+exp (-R)) ≤ R*exp (-(R-T)/(2*d)) := by
  dsimp only
  let R : ℝ := 2*d
  have rp : 0<R := by dsimp [R]; positivity
  have ep := exp_pos (-R)
  have e1 : exp (-R)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  change 0<R*exp (-R) ∧ R*exp (-R)<R ∧ R-R*exp (-R)<log (R/(R*exp (-R))) ∧
    R/exp 1*(1+exp (-R))≤R*exp (-(R-R*exp (-R))/R)
  refine ⟨mul_pos rp ep,by simpa using mul_lt_mul_of_pos_left e1 rp,?_,?_⟩
  · have ratio : R/(R*exp (-R))=exp R := by rw [exp_neg]; field_simp
    rw [ratio,log_exp]
    linarith [mul_pos rp ep]
  · have exponent : -(R-R*exp (-R))/R = -1+exp (-R) := by field_simp; ring
    rw [exponent,exp_add,exp_neg (1:ℝ),div_eq_mul_inv,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ rp.le
    exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (exp (-R)))
      (inv_nonneg.mpr (exp_pos (1:ℝ)).le)

end
end EmptyBoxes
