import TightJoints.Curves.Parametrized
import TightJoints.Curves.ParametricTangent
import TightJoints.Curves.GlobalOperator

namespace TightJoints.Curves.Parabola
open MvPolynomial KKEntropy.Joints
noncomputable section

/-- The parabola used to check the global tangency claim has Hilbert
function 2n+1: every t^m with m ≤ 2n lifts to x^(m mod 2)y^(m/2). -/
def curve : Curve 2 ℚ :=
  parametrized ![Polynomial.X,Polynomial.X^2] 2 (by decide)
    (fun i => by fin_cases i <;> norm_num) ⟨0,rfl⟩ (fun n m le => by
      refine ⟨X 0 ^ (m%2) * X 1 ^ (m/2), ?_, ?_⟩
      · apply (totalDegree_mul ..).trans
        have x := totalDegree_pow (X 0 : Ambient 2 ℚ) (m%2)
        have y := totalDegree_pow (X 1 : Ambient 2 ℚ) (m/2)
        simp only [totalDegree_X, mul_one] at x y
        omega
      · simp only [map_mul,map_pow,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one, ←pow_mul, ←pow_add]
        congr 1; omega)

theorem degree : curve.degree = 2 := rfl

theorem regular_origin : curve.Regular 0 ∧ axis 0 ∈ curve.tangent 0 := by
  let g : Fin 2 → Polynomial ℚ := ![Polynomial.X,Polynomial.X^2]
  have value : (fun i => (g i).eval 0) = (0 : Point 2 ℚ) := by funext i; fin_cases i <;> simp [g]
  have dir : (fun i => (g i).derivative.eval 0) = axis 0 := by funext i; fin_cases i <;> simp [g,axis]
  have onCurve := on_parameter curve g rfl 0
  have tangent := tangent_parameter curve g rfl 0
  rw [value] at onCurve
  rw [value,dir] at tangent
  refine ⟨regular_axis curve 0 0 onCurve tangent ?_, tangent⟩
  intro v hv j ne
  have eq : equation ∈ curve.ideal := equation_zero
  have h := hv equation eq
  fin_cases j
  · exact (ne rfl).elim
  · simpa [equation, Fin.sum_univ_two] using h

theorem not_global_for_regular_curve : curve.Regular 0 ∧ axis 0 ∈ curve.tangent 0 ∧
    ¬ ∃ c : ℚ, ∀ f ∈ curve.ideal, Kakeya.hasse (Finsupp.single 0 1) f + c • f ∈ curve.ideal :=
  ⟨regular_origin.1, regular_origin.2, not_global_first_derivative⟩

end
end TightJoints.Curves.Parabola
