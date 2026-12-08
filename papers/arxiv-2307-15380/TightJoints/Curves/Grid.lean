import TightJoints.Curves.Axes
import TightJoints.Curves.Stages
import TightJoints.GridFailure

namespace TightJoints.Grid
open KKEntropy.Joints Finset Curves
open scoped Topology
noncomputable section

def gridCurve (l : Line) : Curve 2 ℝ := l.elim (fun y => axisLine 0 (y.val:ℝ))
  (fun x => axisLine 1 (x.val:ℝ))

private theorem regular_mark (p : Point) (i : Fin 2) :
    (gridCurve (grid.pick p i)).Regular (grid.point p) ∧
      KKEntropy.Joints.axis i ∈ (gridCurve (grid.pick p i)).tangent (grid.point p) := by
  fin_cases i
  · apply axisLine_regular (0 : Fin 2) (p.2.val : ℝ)
    intro j hj; fin_cases j <;> simp_all [grid]
  · apply axisLine_regular (1 : Fin 2) (p.1.val : ℝ)
    intro j hj; fin_cases j <;> simp_all [grid]

/-- The same grid realized by affine Hilbert-degree-one prime ideals,
with its checked Jacobian tangent at each of the 16 marked incidences. -/
def curveGrid : Curves.Configuration ℝ Point Line 2 where
  point := grid.point
  distinct := grid.distinct
  curve := gridCurve
  pick := grid.pick
  direction := fun _ i => KKEntropy.Joints.axis i
  regular := fun p i => (regular_mark p i).1
  tangent := fun p i => (regular_mark p i).2
  independent := fun _ => by
    have eq : (KKEntropy.Joints.axis : Fin 2 → Fin 2 → ℝ) = (Pi.basisFun ℝ (Fin 2)) := by
      funext i j; simp [KKEntropy.Joints.axis,Pi.basisFun_apply,Pi.single_apply,eq_comm]
    rw [eq]; exact (Pi.basisFun ℝ (Fin 2)).linearIndependent

theorem marks_agree (l : Line) : curveGrid.curvePoints l=grid.linePoints l := by
  ext p
  rw [Curves.Configuration.mem_curvePoints,KKEntropy.Joints.Configuration.mem_linePoints,
    KKEntropy.Joints.Configuration.mem_star]
  rfl

private theorem chosen_cost (p : Point) (i : Fin 2) : curveGrid.cost (grid.pick p i)=1 := by
  have positive : 0<(curveGrid.curvePoints (grid.pick p i)).card := card_pos.mpr
    ⟨p,(curveGrid.mem_curvePoints _ _).mpr ⟨i,rfl⟩⟩
  have degree (l : Line) : (curveGrid.curve l).degree=1 := by cases l <;> rfl
  rw [Curves.Configuration.cost, degree, min_eq_left positive]

theorem curve_beta_agrees : curveGrid.beta weight origin=grid.beta weight origin := by
  funext i
  simp only [Curves.Configuration.beta, show curveGrid.pick=grid.pick from rfl,marks_agree,chosen_cost,
    KKEntropy.Joints.Configuration.beta,KKEntropy.Joints.Configuration.lineWeight]

def gridTimestamp (n : ℕ) : Curves.Timestamp Point n where
  time := timestamp weight_pos tieOrder_injective
  increasing := stage_increasing weight_pos tieOrder

theorem curve_tests_agree (n t : ℕ) (p : Point) :
    curveGrid.timedTests (gridTimestamp n) t p = recordedTests grid n weight tieOrder p t := by
  ext a
  simp only [Curves.Configuration.timedTests,recordedTests,mem_filter,
    show curveGrid.pick=grid.pick from rfl,marks_agree,chosen_cost,one_mul]
  rfl

/-- Printed Lemma 5.4 fails at full time on a regular, degree-one curve
configuration. The missing normalized volume is at least 1/200. -/
theorem not_printed_lemma5_4 :
    ¬Filter.Tendsto (fun n => ((curveGrid.timedTests (gridTimestamp n) (finalTime n) origin).card:ℝ)*
      (1/(n:ℝ))^2) Filter.atTop (𝓝 (polyVolume (curveGrid.beta weight origin) 1)) := by
  simp only [curve_tests_agree,curve_beta_agrees]
  exact not_printed_full_cutoff

end
end TightJoints.Grid
