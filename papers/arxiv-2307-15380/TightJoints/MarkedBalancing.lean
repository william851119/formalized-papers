import TightJoints.SourceDefinitions
import TightJoints.CriticalBalancing

namespace TightJoints.Lines
open Finset KKEntropy.Joints
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    (C : Configuration K P L d)

/-- Use only those lines that occur in a chosen incidence. The point index type
is preserved, so the resulting weights can be used in the original configuration. -/
private def markedLines : Configuration K P (C.linesOn univ) d where
  point := C.point
  distinct := C.distinct
  base l := C.base l
  direction l := C.direction l
  pick p i := ⟨C.pick p i,(C.mem_linesOn ..).mpr ⟨p,mem_univ _,(C.mem_star ..).mpr ⟨i,rfl⟩⟩⟩
  incident := C.incident
  independent := C.independent

omit [Fintype L] in
private theorem marked_points (l : C.linesOn univ) :
    (markedLines C).linePoints l = C.linePoints l.val := by
  ext p
  simp only [Configuration.mem_linePoints,Configuration.mem_star]
  exact ⟨fun ⟨i,h⟩ => ⟨i,congrArg Subtype.val h⟩,fun ⟨i,h⟩ => ⟨i,Subtype.ext h⟩⟩

/-- Lemma 3.11, with the number of used lines in the average. This form applies
even if the original collection also contains unselected lines. -/
theorem lemma3_11_marked [Nonempty P] (critical : GeometricallyCritical C) :
    ∃ z : P → ℝ, (∀ p, 0 < z p) ∧ ∀ p,
      (∑ i, (C.lineWeight (C.pick p i) : ℝ)*z p/(∑ q ∈ C.linePoints (C.pick p i), z q)) =
        (d:ℝ)-(C.linesOn univ).card/Fintype.card P := by
  let D := markedLines C
  have crit : GeometricallyCritical D := by
    intro P' L' _ _ hp C' smaller
    apply lt_of_le_of_lt _ (critical P' L' hp C' smaller)
    apply Nat.mul_le_mul_left
    simpa only [Fintype.card_coe] using (card_le_univ (C.linesOn univ))
  have used : D.linesOn univ = univ := by
    apply eq_univ_of_forall
    intro l
    apply (D.linePoints_nonempty_iff l).mp
    exact (marked_points C l).symm ▸ (C.linePoints_nonempty_iff l.val).mpr l.property
  obtain ⟨z,pos,bal⟩ := TightJoints.Configuration.lemma3_11 D (critical_on_restrictions D crit) used
  refine ⟨z,pos,fun p => ?_⟩
  have pick (i : Fin d) : ((markedLines C).pick p i).val = C.pick p i := rfl
  simpa only [D,Configuration.lineWeight,marked_points,Fintype.card_coe,pick] using bal p

private def threeLines : Configuration ℚ Unit (Fin 3) 2 where
  point _ := 0
  distinct := fun _ _ _ => Subsingleton.elim _ _
  base _ := 0
  direction := Fin.lastCases (fun _ => 1) (fun i => Pi.basisFun ℚ (Fin 2) i)
  pick _ i := i.castSucc
  incident _ _ := ⟨0,by simp⟩
  independent _ := by
    simpa only [Fin.lastCases_castSucc] using (Pi.basisFun ℚ (Fin 2)).linearIndependent

/-- The literal balancing assertion with the count of all supplied lines.
Three concurrent lines are supplied, and the unique joint marks two. -/
def PrintedBalancingAverage : Prop :=
  GeometricallyCritical threeLines → ∃ z : Unit → ℝ, (∀ p, 0 < z p) ∧ ∀ p,
    (∑ i, (threeLines.lineWeight (threeLines.pick p i) : ℝ)*z p/
      (∑ q ∈ threeLines.linePoints (threeLines.pick p i), z q)) =
      (2:ℝ)-(Fintype.card (Fin 3) : ℝ)/Fintype.card Unit

theorem not_printedBalancingAverage : ¬ PrintedBalancingAverage := by
  have critical : GeometricallyCritical threeLines := by
    intro P' L' _ _ hp B smaller
    have positive : 0 < Fintype.card P' := Fintype.card_pos_iff.mpr hp
    simp at smaller
  intro printed
  obtain ⟨z,_,equal⟩ := printed critical
  have wt (i : Fin 2) : threeLines.lineWeight (threeLines.pick () i) = 0 := by
    apply Nat.sub_eq_zero_of_le
    simpa only [Fintype.card_unit] using card_le_univ (threeLines.linePoints (threeLines.pick () i))
  have := equal ()
  norm_num [wt] at this

end
end TightJoints.Lines
