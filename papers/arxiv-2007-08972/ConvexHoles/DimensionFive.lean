import ConvexHoles.ExtremalBound

namespace ConvexHoles

/-- The assertion that the printed dimension-five number follows by
substituting the cited sequence parameters in Proposition 4. -/
def printedFiveSubstitution : Prop := almostHoleBound 5 ((2:ℝ)^1) 0 ≤ 988

theorem five_substitution : almostHoleBound 5 ((2:ℝ)^1) 0 = 992 := by
  norm_num [almostHoleBound]

theorem refute_printedFiveSubstitution : ¬ printedFiveSubstitution := by
  unfold printedFiveSubstitution
  rw [five_substitution]
  norm_num

end ConvexHoles
