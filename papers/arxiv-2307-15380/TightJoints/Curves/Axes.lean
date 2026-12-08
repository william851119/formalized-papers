import TightJoints.Curves.Parametrized
import TightJoints.Curves.ParametricTangent

namespace TightJoints.Curves
open MvPolynomial KKEntropy.Joints
noncomputable section
variable {K : Type*} [Field K]

def axisParam (i : Fin 2) (c : K) (j : Fin 2) : Polynomial K :=
  if j=i then Polynomial.X else Polynomial.C c

def axisLine (i : Fin 2) (c : K) : Curve 2 K :=
  parametrized (axisParam i c) 1 Nat.one_pos
    (fun j => by by_cases e : j=i <;> simp [axisParam,e]) ⟨i,by simp [axisParam]⟩
    (fun n m small => ⟨X i ^ m,(totalDegree_pow ..).trans (by simpa using small),
      by simp [axisParam]⟩)

theorem axisLine_degree (i : Fin 2) (c : K) : (axisLine i c).degree=1 := rfl

theorem axisLine_regular (i : Fin 2) (c : K) (p : Point 2 K) (fixed : ∀ j, j≠i → p j=c) :
    (axisLine i c).Regular p ∧ axis i ∈ (axisLine i c).tangent p := by
  have value : (fun j => (axisParam i c j).eval (p i)) = p := by
    funext j; by_cases e : j=i <;> simp [axisParam,e,fixed]
  have dir : (fun j => (axisParam i c j).derivative.eval (p i)) = axis i := by
    funext j; by_cases e : j=i <;> simp [axisParam,e,axis]
  have onCurve := on_parameter (axisLine i c) (axisParam i c) rfl (p i)
  have tangent := tangent_parameter (axisLine i c) (axisParam i c) rfl (p i)
  rw [value] at onCurve
  rw [value,dir] at tangent
  refine ⟨regular_axis _ _ i onCurve tangent ?_, tangent⟩
  intro v hv j ne
  have eq : X j - MvPolynomial.C c ∈ (axisLine i c).ideal := by
    change aeval (axisParam i c) (X j - MvPolynomial.C c) = 0
    simp [axisParam,ne]
  have norm := hv (X j-MvPolynomial.C c) eq
  simpa [pderiv_X,Pi.single_apply, mul_ite] using norm

end
end TightJoints.Curves
