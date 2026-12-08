import EvenDegeneracy.Random.Events
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace EvenDegeneracy.Concentration
open Finset Random Real
open scoped Classical
noncomputable section

private def centered (b : Bit) : ℝ := if b=0 then -(1/2) else 1/2

def deviation {k : ℕ} (x : Fin k → Bit) : ℝ := ∑ i,centered (x i)

theorem deviation_eq_count {k : ℕ} (x : Fin k → Bit) :
    deviation x = ((univ.filter (fun i => x i=1)).card:ℝ)-k/2 := by
  have localEq (i) : centered (x i) = (if x i=1 then 1 else 0)-1/2 := by
    rcases bit_cases (x i) with e|e <;> norm_num [centered,e]
  simp [deviation,localEq,sum_sub_distrib,div_eq_mul_inv]

/-- A stopped run is allowed to lose probability mass. Conditional bounds
for each of the two next U-parities give the product bound for every word. -/
theorem word_mass_bound (w : (k : ℕ) → (Fin k → Bit) → ℝ) (N : ℕ) {b : ℝ}
    (hb : 0≤b) (start : ∀ x, w 0 x≤1)
    (next : ∀ k<N, ∀ x : Fin (k+1) → Bit, w (k+1) x ≤ b*w k (fun i => x i.castSucc)) :
    ∀ k≤N, ∀ x, w k x≤b^k := by
  intro k
  induction k with
  | zero => simpa using (fun (_ : 0≤N) x => start x)
  | succ k ih =>
    intro h x
    apply (next k (by omega) x).trans
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (by omega) _) hb

private theorem exp_sum_words (k : ℕ) (u : ℝ) :
    (∑ x : Fin k → Bit,exp (u*deviation x)) = (2*cosh (u/2))^k := by
  have term (x : Fin k → Bit) : exp (u*deviation x) = ∏ i,exp (u*centered (x i)) := by
    rw [deviation,mul_sum,exp_sum]
  have localEq : (∑ b : Bit,exp (u*centered b)) = 2*cosh (u/2) := by
    rw [bit_sum,Real.cosh_eq]
    norm_num only [centered,if_true,one_ne_zero,if_false]
    rw [show u*(-(1/2))= -(u/2) by ring,show u*(1/2)=u/2 by ring]
    ring
  simp only [term,←Fintype.prod_sum (fun (_ : Fin k) (b : Bit) => exp (u*centered b)),
    localEq,prod_const,card_univ,Fintype.card_fin]

/-- Two-sided Chernoff bound for the U rounds. Only an upper bound on
the probability of each parity word is used, so stopping on failure is permitted. -/
theorem prefix_tail {k : ℕ} (w : (Fin k → Bit) → ℝ) {b t u : ℝ} (hb : 0≤b)
    (hu : 0≤u) (upper : ∀ x, w x≤b^k) :
    (∑ x,if t ≤ |deviation x| then w x else 0) ≤
      2*(2*b)^k * exp ((k:ℝ)*u^2/8 - u*t) := by
  have point (x : Fin k → Bit) :
      (if t ≤ |deviation x| then w x else 0) ≤
        b^k*exp (-(u*t))*(exp (u*deviation x)+exp ((-u)*deviation x)) := by
    split
    · rename_i out
      have lower : 1≤exp (-(u*t))*(exp (u*deviation x)+exp ((-u)*deviation x)) := by
        rcases le_abs.mp out with high | low
        · have := mul_le_mul_of_nonneg_left high hu
          have z : 1≤exp (-(u*t))*exp (u*deviation x) := by rw [←exp_add,one_le_exp_iff]; linarith
          nlinarith [mul_pos (exp_pos (-(u*t))) (exp_pos ((-u)*deviation x))]
        · have := mul_le_mul_of_nonneg_left low hu
          have z : 1≤exp (-(u*t))*exp ((-u)*deviation x) := by rw [←exp_add,one_le_exp_iff]; nlinarith
          nlinarith [mul_pos (exp_pos (-(u*t))) (exp_pos (u*deviation x))]
      exact (upper x).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left lower (pow_nonneg hb k))
    · positivity
  apply (sum_le_sum (fun x _ => point x)).trans
  rw [←mul_sum,sum_add_distrib,exp_sum_words,exp_sum_words,neg_div,cosh_neg]
  have gauss := pow_le_pow_left₀ (by positivity : 0≤2*cosh (u/2))
    (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq (u/2)) (by norm_num : (0:ℝ)≤2)) k
  calc
    _ ≤ b^k*exp (-(u*t))*(2*(2*exp ((u/2)^2/2))^k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,←exp_nat_mul,exp_sub,exp_neg]
      rw [show (k:ℝ)*((u/2)^2/2)=k*u^2/8 by ring]
      ring

end
end EvenDegeneracy.Concentration
