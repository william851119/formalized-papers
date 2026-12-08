import GraphPolyNormal.Normal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GraphPolyNormal
open Polynomial Finset
noncomputable section

/-- Multiplication of each coefficient by its degree. -/
def eulerDerivative (P : ℝ[X]) := X*P.derivative

theorem eulerDerivative_coeff (P : ℝ[X]) (k : ℕ) :
    (eulerDerivative P).coeff k = (k:ℝ)*P.coeff k := by
  cases k with
  | zero => simp [eulerDerivative]
  | succ k => simp [eulerDerivative,coeff_X_mul,coeff_derivative,mul_comm]

theorem eulerDerivative_mul (P Q : ℝ[X]) :
    eulerDerivative (P*Q)=eulerDerivative P*Q+P*eulerDerivative Q := by
  simp only [eulerDerivative,derivative_mul]
  ring

theorem eulerDerivative_add (P Q : ℝ[X]) :
    eulerDerivative (P+Q)=eulerDerivative P+eulerDerivative Q := by
  simp [eulerDerivative,mul_add]

private theorem eval_one_extended (P : ℝ[X]) (S : Finset ℕ) (incl : P.support⊆S) :
    P.eval 1=∑k∈S,P.coeff k := by
  rw [eval_eq_sum,sum_def]
  simp only [one_pow,mul_one]
  apply sum_subset incl
  exact fun k _ h=>notMem_support_iff.mp h

theorem coeff_mass_sum (P : ℝ[X]) (h : P.eval 1≠0) : ∑k∈P.support,mass P k=1 := by
  unfold mass
  rw [←sum_div,←eval_one_extended P P.support (Subset.rfl),div_self h]

theorem coeff_mean_euler (P : ℝ[X]) :
    mean P=(eulerDerivative P).eval 1/P.eval 1 := by
  have sub (Q : ℝ[X]) : (eulerDerivative Q).support⊆Q.support := by
    intro k hk
    contrapose! hk
    simp [eulerDerivative_coeff,notMem_support_iff.mp hk]
  rw [eval_one_extended (eulerDerivative P) P.support (sub P),sum_div]
  simp only [mean,mass,eulerDerivative_coeff,mul_div_assoc]

theorem coeff_variance_euler (P : ℝ[X]) (h : P.eval 1≠0) :
    variance P=(eulerDerivative (eulerDerivative P)).eval 1/P.eval 1-(mean P)^2 := by
  have sub : (eulerDerivative (eulerDerivative P)).support⊆P.support := by
    intro k hk
    contrapose! hk
    simp [eulerDerivative_coeff,notMem_support_iff.mp hk]
  have moment : (eulerDerivative (eulerDerivative P)).eval 1/P.eval 1 =
      ∑k∈P.support,(k:ℝ)^2*mass P k := by
    rw [eval_one_extended _ _ sub,sum_div]
    simp only [eulerDerivative_coeff,mass,mul_div_assoc,pow_two,mul_assoc]
  rw [moment,variance]
  calc
    _ = ∑k∈P.support, ((k:ℝ)^2*mass P k-2*mean P*((k:ℝ)*mass P k)+(mean P)^2*mass P k) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,coeff_mass_sum P h,←mean]
      ring

theorem coeff_mean_mul (P Q : ℝ[X]) (hp : P.eval 1≠0) (hq : Q.eval 1≠0) :
    mean (P*Q)=mean P+mean Q := by
  simp only [coeff_mean_euler,eulerDerivative_mul,eval_mul,eval_add]
  field_simp

theorem coeff_variance_mul (P Q : ℝ[X]) (hp : P.eval 1≠0) (hq : Q.eval 1≠0) :
    variance (P*Q)=variance P+variance Q := by
  have hn : (P*Q).eval 1≠0 := by rw [eval_mul]; exact mul_ne_zero hp hq
  rw [coeff_variance_euler _ hn,coeff_variance_euler _ hp,coeff_variance_euler _ hq,
    coeff_mean_mul P Q hp hq]
  simp only [coeff_mean_euler,eulerDerivative_mul,eulerDerivative_add,eval_mul,eval_add]
  field_simp
  ring

/-- Equation (3), expressed in terms of ordinary polynomial derivatives. -/
theorem variance_derivatives (P : ℝ[X]) (nonzero : P.eval 1≠0) :
    variance P=(P.eval 1*(P.derivative.eval 1+P.derivative.derivative.eval 1)-
      (P.derivative.eval 1)^2)/(P.eval 1)^2 := by
  rw [coeff_variance_euler _ nonzero,coeff_mean_euler]
  simp only [eulerDerivative,derivative_mul,derivative_X,one_mul,eval_mul,eval_X,eval_add]
  field_simp

end
end GraphPolyNormal
