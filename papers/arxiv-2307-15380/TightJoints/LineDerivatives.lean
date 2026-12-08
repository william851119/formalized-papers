import TightJoints.LineCoordinates
import TightJoints.Structural.ChartTransition
import TightJoints.Curves.Differential

namespace TightJoints.Lines
open KKEntropy.Joints Structural Curves Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ}

theorem proposition2_4_point (A : AffineChart K d) (p : Vector d K) (m : ℕ) (f : Poly (Fin d) K) :
    Vanishes m p (pull A f) ↔ Vanishes m (A p) f := vanishes_pull A p m f

/-- Corollary 2.6 on both points and entire lines. -/
theorem corollary2_6 (p v : Vector d K) (m : ℕ) (a : Fin d →₀ ℕ) (f : Poly (Fin d) K) :
    (Vanishes m p f → Vanishes (m-a.degree) p (hasse a f)) ∧
    (VanishesOnLine p v m f → VanishesOnLine p v (m-a.degree) (hasse a f)) := by
  refine ⟨fun h => derivative_vanishes h a,?_⟩
  intro line b low
  have total : (b+a).degree < m := by rw [map_add]; omega
  rw [hasse_comp,smul_eq_C_mul,map_mul,line _ total,mul_zero]

/-- Definition 2.7 uses a polynomial-valued differential operator, which may
be evaluated at any point after choosing the frame at p. -/
def jointOperator (C : KKEntropy.Joints.Configuration K P L d) (p : P)
    (a : Fin d →₀ ℕ) (f : Poly (Fin d) K) :=
  pull (C.chart p).symm (hasse a (pull (C.chart p) f))

private theorem pure_at (p : Vector d K) (i : Fin d) (k : ℕ) (f : Poly (Fin d) K) :
    eval p (hasse (Finsupp.single i k) f) = (lineRestriction p (axis i) f).coeff k := by
  rw [eval_hasse,←axis_coeff,←pull_translation,restrict_pull]
  simp

/-- Proposition 2.8, for a linear transformation that carries one chosen axis
to the other. Its value at the origin is fixed. -/
theorem proposition2_8 (A : Vector d K ≃ₗ[K] Vector d K) (i j : Fin d)
    (fixes : A (axis i) = axis j) (k : ℕ) (f : Poly (Fin d) K) :
    eval 0 (hasse (Finsupp.single i k) (pull A.toAffineEquiv f)) =
      eval 0 (hasse (Finsupp.single j k) f) := by
  rw [pure_at,pure_at,restrict_pull]
  change ((lineRestriction (A 0) (A (axis i))) f).coeff k = _
  rw [map_zero,fixes]

private theorem joint_pure (C : KKEntropy.Joints.Configuration K P L d) (p : P) (i : Fin d)
    (x : Vector d K) (k : ℕ) (f : Poly (Fin d) K) :
    eval x (jointOperator C p (Finsupp.single i k) f) =
      (lineRestriction x (C.direction (C.pick p i)) f).coeff k := by
  rw [jointOperator,eval_pull,pure_at,restrict_pull,AffineEquiv.apply_symm_apply,axis_image]

/-- Corollary 2.9. A shared marked line gives the same pure operator value
in both frames, including when both sides are evaluated at the first joint. -/
theorem corollary2_9 (C : KKEntropy.Joints.Configuration K P L d) (p q : P) (i j : Fin d)
    (shared : C.pick p i = C.pick q j) (k : ℕ) (x : Vector d K) (f : Poly (Fin d) K) :
    eval x (jointOperator C p (Finsupp.single i k) f) = eval x (jointOperator C q (Finsupp.single j k) f) := by
  rw [joint_pure,joint_pure,shared]

end
end TightJoints.Lines
