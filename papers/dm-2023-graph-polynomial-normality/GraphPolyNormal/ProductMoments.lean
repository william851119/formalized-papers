import GraphPolyNormal.CoefficientMoments
import GraphPolyNormal.BernoulliFactor
import Mathlib.Tactic.Positivity

namespace GraphPolyNormal
open Polynomial Finset
noncomputable section

theorem row_eval_positive {ι : Type*} [Fintype ι] {P : ℝ[X]} {c : ℝ} (r : ι→ℝ)
    (hc : 0<c) (hr : ∀i,0≤r i) (fac : P=C c*∏i,(X+C (r i))) : 0<P.eval 1 := by
  rw [fac,eval_mul,eval_C,eval_prod]
  apply mul_pos hc (prod_pos _)
  intro i _
  simp only [eval_add,eval_X,eval_C]
  linarith [hr i]

private theorem mul_coeff_nn {P Q : ℝ[X]} (hP : ∀k,0≤P.coeff k) (hQ : ∀k,0≤Q.coeff k) (k : ℕ) :
    0≤(P*Q).coeff k := by
  rw [coeff_mul]
  exact sum_nonneg (fun i _=>mul_nonneg (hP _) (hQ _))

theorem coeff_mass_nonneg {ι : Type*} [Fintype ι] {P : ℝ[X]} {c : ℝ} (r : ι→ℝ)
    (hc : 0<c) (hr : ∀i,0≤r i) (fac : P=C c*∏i,(X+C (r i))) (k : ℕ) : 0≤mass P k := by
  apply div_nonneg _ (row_eval_positive r hc hr fac).le
  rw [fac,coeff_C_mul]
  apply mul_nonneg hc.le
  have nonneg (S : Finset ι) : ∀j,0≤(∏i∈S,(X+C (r i):ℝ[X])).coeff j := by
    classical
    induction S using Finset.induction_on with
    | empty => intro j; simp [coeff_one]; split <;> norm_num
    | insert i S hi ih =>
      rw [prod_insert hi]
      apply mul_coeff_nn _ ih
      intro j
      rw [coeff_add,coeff_X,coeff_C]
      split_ifs <;> simp_all
  exact nonneg univ k

private theorem linear_moments (r : ℝ) (hr : 0≤r) :
    mean (X+C r)=1/(1+r) ∧ variance (X+C r)=bernoulliVar (1/(1+r)) := by
  have ne : (X+C r).eval 1≠0 := by simp; linarith
  rw [coeff_variance_euler _ ne,coeff_mean_euler]
  simp only [eulerDerivative,derivative_add,derivative_X,derivative_C,add_zero,mul_one,
    eval_X,eval_add,eval_C,bernoulliVar]
  constructor
  · trivial
  · ring

private theorem factor_moments {ι : Type*} (S : Finset ι) (r : ι→ℝ) (hr : ∀i,0≤r i) :
    let P : ℝ[X] := ∏i∈S,(X+C (r i))
    0<P.eval 1 ∧ mean P=∑i∈S,1/(1+r i) ∧ variance P=∑i∈S,bernoulliVar (1/(1+r i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [coeff_mean_euler,coeff_variance_euler _ (by simp : (1:ℝ[X]).eval 1≠0),eulerDerivative]
  | insert i S hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    have pos : 0<(X+C (r i)).eval 1 := by simp; linarith [hr i]
    rw [coeff_mean_mul _ _ pos.ne' ih.1.ne',coeff_variance_mul _ _ pos.ne' ih.1.ne',
      (linear_moments (r i) (hr i)).1,(linear_moments (r i) (hr i)).2,ih.2.1,ih.2.2,eval_mul]
    exact ⟨mul_pos pos ih.1,rfl,rfl⟩

private theorem constant_moments {c : ℝ} (hc : 0<c) :
    mean (C c)=0 ∧ variance (C c)=0 := by
  simp [coeff_mean_euler,coeff_variance_euler _ (by simpa using hc.ne' : (C c).eval 1≠0),eulerDerivative]

theorem coeff_mean_product {ι : Type*} [Fintype ι] {P : ℝ[X]} {c : ℝ} (r : ι→ℝ)
    (hc : 0<c) (hr : ∀i,0≤r i) (fac : P=C c*∏i,(X+C (r i))) :
    mean P=∑i,1/(1+r i) := by
  have h := factor_moments univ r hr
  rw [fac,coeff_mean_mul _ _ (by simpa using hc.ne') h.1.ne',(constant_moments hc).1,zero_add]
  exact h.2.1

theorem coeff_variance_product {ι : Type*} [Fintype ι] {P : ℝ[X]} {c : ℝ} (r : ι→ℝ)
    (hc : 0<c) (hr : ∀i,0≤r i) (fac : P=C c*∏i,(X+C (r i))) :
    variance P=∑i,bernoulliVar (1/(1+r i)) := by
  have h := factor_moments univ r hr
  rw [fac,coeff_variance_mul _ _ (by simpa using hc.ne') h.1.ne',(constant_moments hc).2,zero_add]
  exact h.2.2

end
end GraphPolyNormal
