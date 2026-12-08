import TightJoints.Curves.Basic
import KKEntropy.Joints.Axis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fin.VecNotation

namespace TightJoints.Curves
open Module MvPolynomial Finset KKEntropy.Joints
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

theorem evaluate_parameter (g : Fin d → Polynomial K) (t : K) (f : Ambient d K) :
    (aeval g f).eval t = eval (fun i => (g i).eval t) f := by
  have eq : (Polynomial.aeval t).comp (aeval g) = aeval (fun i => (g i).eval t) := by ext; simp
  exact DFunLike.congr_fun eq f

theorem derivative_parameter (g : Fin d → Polynomial K) (f : Ambient d K) :
    Polynomial.derivative (aeval g f) = ∑ i, (g i).derivative * aeval g (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C z => simp
  | add f h hf hh => simp [hf,hh,mul_add,sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul,aeval_X,Polynomial.derivative_mul,hf,sum_mul]
    have rule (i : Fin d) :
        (g i).derivative * aeval g (pderiv i (f*X j)) =
          (g i).derivative * aeval g (pderiv i f) * g j +
          (if i=j then aeval g f * (g j).derivative else 0) := by
      by_cases same : i=j
      · subst i; simp [Derivation.leibniz, smul_eq_mul]; ring
      · simp [Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne (Ne.symm same), same]; ring
    simp only [rule,sum_add_distrib]
    simp

theorem on_parameter (C : Curve d K) (g : Fin d → Polynomial K)
    (ideal : C.ideal = RingHom.ker (aeval g : Ambient d K →ₐ[K] Polynomial K)) (t : K) :
    C.On (fun i => (g i).eval t) := by
  intro f hf
  rw [ideal] at hf
  change aeval g f = 0 at hf
  rw [← evaluate_parameter, hf, Polynomial.eval_zero]

theorem tangent_parameter (C : Curve d K) (g : Fin d → Polynomial K)
    (ideal : C.ideal = RingHom.ker (aeval g : Ambient d K →ₐ[K] Polynomial K)) (t : K) :
    (fun i => (g i).derivative.eval t) ∈ C.tangent (fun i => (g i).eval t) := by
  intro f hf
  rw [ideal] at hf
  change aeval g f = 0 at hf
  have eq := congrArg (Polynomial.eval t) (derivative_parameter g f)
  simpa only [hf, map_zero, Polynomial.eval_zero,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    evaluate_parameter] using eq.symm

theorem regular_axis (C : Curve 2 K) (p : Point 2 K) (i : Fin 2) (onCurve : C.On p)
    (tangent : (axis i : Point 2 K) ∈ C.tangent p)
    (normal : ∀ v ∈ C.tangent p, ∀ j, j ≠ i → v j=0) : C.Regular p := by
  have eq : C.tangent p = Submodule.span K {axis i} := by
    apply le_antisymm
    · intro v hv
      have same : v i • (axis i : Point 2 K) = v := by
        funext j
        by_cases e : j=i
        · subst j; simp [axis]
        · simp [axis, e, normal _ hv _ e]
      exact same ▸ (Submodule.span K {axis i}).smul_mem _ (Submodule.mem_span_singleton_self _)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr tangent)
  refine ⟨onCurve, ?_⟩
  rw [eq,finrank_span_singleton]
  intro h
  exact one_ne_zero (α := K) (by simpa [axis] using congrFun h i)

end
end TightJoints.Curves
