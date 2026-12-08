import TightJoints.Curves.Basic
import TightJoints.Curves.Parabola
import TightJoints.Curves.Grid
import KKEntropy.Joints.Critical

namespace TightJoints
open Finset KKEntropy.Joints Kakeya
open scoped Classical Topology
noncomputable section
universe u v
variable {K : Type*} [Field K] {d : ℕ}

namespace Curves
/-- Definition 5.6 compares with every smaller geometric configuration in the same space. -/
def GeometricallyCritical (J : Finset (Point d K)) (B : Finset (Curve d K)) : Prop :=
  ∀ (J' : Finset (Point d K)) (B' : Finset (Curve d K)),
    (∀ p ∈ J', IsJoint (B' : Set (Curve d K)) p) → J'.Nonempty → J'.card < J.card →
    J'.card * (∑ l ∈ B, l.degree) < J.card * (∑ l ∈ B', l.degree)

/-- Global ideal preservation in Definition 2.10 specialized to the regular parabola. -/
def PrintedParabolaOperator : Prop :=
  ∃ c : ℚ, ∀ f ∈ Parabola.curve.ideal,
    hasse (Finsupp.single 0 1) f + c • f ∈ Parabola.curve.ideal

theorem not_printedParabolaOperator : ¬ PrintedParabolaOperator :=
  Parabola.not_global_for_regular_curve.2.2
end Curves

namespace Grid
def PrintedCurveApproximation : Prop :=
  Filter.Tendsto (fun n => ((curveGrid.timedTests (gridTimestamp n) (finalTime n) origin).card : ℝ) *
    (1/(n:ℝ))^2) Filter.atTop (𝓝 (polyVolume (curveGrid.beta weight origin) 1))

theorem not_printedCurveApproximation : ¬ PrintedCurveApproximation := not_printed_lemma5_4
end Grid

namespace Lines
variable {P : Type u} {L : Type v} (C : Configuration K P L d)
/-- Definition 3.2. The selected derivative vanishes at each marked point and index. -/
def VanishesOnTests (A : P → Set (Exponent d)) (f : Poly (Fin d) K) : Prop :=
  ∀ p, ∀ a ∈ A p, C.jet p a f = 0

/-- The comparison in Definition 3.10 includes configurations outside the given family. -/
def GeometricallyCritical [Fintype P] [Fintype L] (_C : Configuration K P L d) : Prop :=
  ∀ (P' : Type u) (L' : Type v) [Fintype P'] [Fintype L'], Nonempty P' →
    Configuration K P' L' d → Fintype.card P' < Fintype.card P →
    Fintype.card P' * Fintype.card L < Fintype.card L' * Fintype.card P

theorem critical_on_restrictions [Fintype P] [Fintype L]
    (h : GeometricallyCritical C) : C.Critical := by
  intro S nonempty proper
  have lt : S.card < Fintype.card P := by
    rw [← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩)
  have h' := h S (C.linesOn S) nonempty.to_subtype (C.induced S) (by simpa using lt)
  simpa only [Fintype.card_coe] using h'
end Lines
end
end TightJoints
