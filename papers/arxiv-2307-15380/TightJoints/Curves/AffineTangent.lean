import TightJoints.Curves.Affine

namespace TightJoints.Curves

open MvPolynomial Module Finset KKEntropy.Joints
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

private theorem chart_X_derivative (A : Chart d K) (j i : Fin d) :
    pderiv i (pull A (X j)) = MvPolynomial.C (A.linear (axis i) j) := by
  rw [chart_X]
  simp only [map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  simp

/-- The ordinary Jacobian chain rule in the coordinates of a joint. -/
theorem chart_derivative (A : Chart d K) (q : Point d K) (i : Fin d) (f : Ambient d K) :
    eval q (pderiv i (pull A f)) =
      ∑ j, A.linear (axis i) j * eval (A q) (pderiv j f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C z =>
    rw [show pull A (MvPolynomial.C z) = MvPolynomial.C z from (pull A).commutes z]
    simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, mul_add, sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      chart_eval, chart_eval, eval_X, chart_X_derivative, eval_C, hf]
    have rule (k : Fin d) : A.linear (axis i) k * eval (A q) (pderiv k (f * X j)) =
        A q j * (A.linear (axis i) k * eval (A q) (pderiv k f)) +
          (if k=j then A.linear (axis i) j * eval (A q) f else 0) := by
      by_cases eq : k=j
      · subst k; simp [Derivation.leibniz, smul_eq_mul]; ring
      · simp [Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne (Ne.symm eq), eq]
        ring
    simp_rw [rule]
    rw [sum_add_distrib, ← mul_sum]
    simp
    ring

private theorem chart_dot (A : Chart d K) (q v : Point d K) (f : Ambient d K) :
    ∑ i, v i * eval q (pderiv i (pull A f)) =
      ∑ k, A.linear v k * eval (A q) (pderiv k f) := by
  simp_rw [chart_derivative, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, chart_linear_combination]

theorem Curve.tangent_pullback (C : Curve d K) (A : Chart d K) (q v : Point d K) :
    v ∈ (C.pullback A).tangent q ↔ A.linear v ∈ C.tangent (A q) := by
  constructor
  · intro h f hf; rw [← chart_dot]; exact h _ ((C.pullback_mem A f).mpr hf)
  · intro h g hg
    obtain ⟨f, rfl⟩ := (pull A).surjective g
    rw [chart_dot]; exact h f ((C.pullback_mem A f).mp hg)

theorem Curve.regular_pullback (C : Curve d K) (A : Chart d K) (q : Point d K) :
    (C.pullback A).Regular q ↔ C.Regular (A q) := by
  have eq : ((C.pullback A).tangent q).map A.linear.toLinearMap = C.tangent (A q) := by
    ext w
    obtain ⟨v, rfl⟩ := A.linear.surjective w
    constructor
    · rintro ⟨u, hu, eq⟩
      exact eq ▸ (C.tangent_pullback A q u).mp hu
    · intro h
      exact ⟨v, (C.tangent_pullback A q v).mpr h, rfl⟩
  unfold Curve.Regular
  rw [C.pullback_on, ← eq, LinearEquiv.finrank_map_eq]

end
end TightJoints.Curves
