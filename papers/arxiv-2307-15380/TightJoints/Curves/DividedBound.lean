import TightJoints.Curves.Axes
import TightJoints.Curves.Parabola
import TightJoints.Curves.Configuration
import TightJoints.Curves.MixedJet

namespace TightJoints.Curves
open Module MvPolynomial Finset KKEntropy.Joints
open scoped Classical
noncomputable section

private def curves : Fin 2 → Curve 2 ℚ := ![Parabola.curve,axisLine 1 0]

private theorem regular (i : Fin 2) : (curves i).Regular 0 ∧ axis i ∈ (curves i).tangent 0 := by
  fin_cases i
  · exact Parabola.regular_origin
  · exact axisLine_regular 1 0 0 fun _ _ => rfl

/-- One joint of the degree-two parabola and the vertical line, with
independent tangents. The parabola has just one marked point. -/
def parabolaJoint : TightJoints.Curves.Configuration ℚ Unit (Fin 2) 2 where
  point := fun _ => 0
  distinct := fun _ _ _ => Subsingleton.elim ..
  curve := curves
  pick := fun _ i => i
  direction := fun _ i => axis i
  regular := fun _ i => (regular i).1
  tangent := fun _ i => (regular i).2
  independent := fun _ => by
    have eq : (axis : Fin 2 → Fin 2 → ℚ) = (Pi.basisFun ℚ (Fin 2)) := by
      funext i j; simp [axis,Pi.basisFun_apply,Pi.single_apply,eq_comm]
    rw [eq]; exact (Pi.basisFun ℚ (Fin 2)).linearIndependent

/-- The divided claim of Lemma 5.1, on every curve with nonzero
denominator. A real lower bound is expressed through all integer orders
strictly below it. -/
def PrintedLemma5_1 : Prop :=
  ∀ {K P L : Type} [Field K] [Fintype P] {d n : ℕ} (C : TightJoints.Curves.Configuration K P L d)
    (r : P → ℕ) (f : Ambient d K), f.totalDegree ≤ n → (∀ p, Kakeya.Vanishes (r p) (C.point p) f) →
    ∀ l, (C.curvePoints l).card ≠ (C.curve l).degree → ∀ a : Fin d →₀ ℕ,
    (a.degree:ℝ) < ((∑ p∈C.curvePoints l,(r p : ℝ)) - (n:ℝ)*(C.curve l).degree) /
      ((C.curvePoints l).card - ((C.curve l).degree:ℝ)) → Kakeya.hasse a f ∈ (C.curve l).ideal

theorem not_printed_lemma5_1 : ¬ PrintedLemma5_1 := by
  intro printed
  have points : parabolaJoint.curvePoints 0 = univ := by
    apply eq_univ_of_forall
    intro p
    exact (parabolaJoint.mem_curvePoints 0 p).mpr ⟨0,rfl⟩
  have size : (parabolaJoint.curvePoints 0).card=1 := by simp [points]
  have dg : (parabolaJoint.curve 0).degree=2 := rfl
  have false_mem := printed (n := 1) parabolaJoint (fun _ => 0) 1 (by simp)
    (fun _ _ h => (Nat.not_lt_zero _ h).elim) 0 (by rw [size,dg]; decide) 0 (by
      norm_num [size,dg])
  have eq : Kakeya.hasse (0 : Fin 2 →₀ ℕ) (1 : Ambient 2 ℚ) = 1 :=
    DFunLike.congr_fun (hasse_zero_end (d := 2) (K := ℚ)) 1
  rw [eq] at false_mem
  exact (parabolaJoint.curve 0).prime.ne_top ((parabolaJoint.curve 0).ideal.eq_top_iff_one.mpr false_mem)

end
end TightJoints.Curves
