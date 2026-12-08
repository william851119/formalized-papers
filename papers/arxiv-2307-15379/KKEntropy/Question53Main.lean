import KKEntropy.QuestionEstimates
import KKEntropy.Joints.ColoredLines
import KKEntropy.RainbowBlowup

namespace KKEntropy.Questions
open Finset
open scoped Classical
noncomputable section

/-- The known six bound applies at every suspension parameter. -/
theorem question5_3_six (δ : ℕ) : Question5_3Bound δ 6 := by
  apply question5_3_of_multijoints _ δ
  intro P L _ _ C h
  simpa using Joints.colored_lines (d:=3) (by decide) C h

/-- The coloring of the four vertices in Figure 1 attains the constant two. -/
theorem question5_3_attains_two :
    ∃ R B G : Finset (Finset (Fin 4)), (∀ E∈R∪B∪G,E.card=2) ∧ Disjoint R B ∧
      Disjoint R G ∧ Disjoint B G ∧ 0<R.card*B.card*G.card ∧
      (colorSets 0 R B G).card^2=2*R.card*B.card*G.card := by
  let R : Finset (Finset (Fin 4)) := {{0,1},{2,3}}
  let B : Finset (Finset (Fin 4)) := {{0,2},{1,3}}
  let G : Finset (Finset (Fin 4)) := {{0,3},{1,2}}
  exact ⟨R,B,G,by decide +kernel⟩

end
end KKEntropy.Questions
