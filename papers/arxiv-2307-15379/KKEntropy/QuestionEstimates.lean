import KKEntropy.QuestionFlats
import KKEntropy.Question53

namespace KKEntropy.Questions
open Finset
open scoped Classical
noncomputable section

/-- The affine plane case of Tidor–Yu–Zhao, Theorem 1.10(a), required by
Question 5.1. The coefficient is their explicit factorial expression. -/
def ThreePlanesEstimate : Prop :=
  ∀ (P L : Type) [Fintype P] [Fintype L] (C : ThreeFlatConfiguration P L 6),
    (∀ l,Module.finrank ℝ (C.flat l).direction=2) →
    ((Fintype.card P:ℝ)^2) ≤ ((Nat.factorial 6):ℝ)/((Nat.factorial 2)^3*3^3)*(Fintype.card L:ℝ)^3

/-- The case of two lines and a plane of the same external estimate. -/
def TwoLinesPlaneEstimate : Prop :=
  ∀ (P L₂ L₁ : Type) [Fintype P] [Fintype L₂] [Fintype L₁]
    (C : ThreeFlatConfiguration P (Sum L₂ L₁) 4),
    (∀ p, (C.pick p 0).isLeft ∧ (C.pick p 1).isRight ∧ (C.pick p 2).isRight) →
    (∀ l,Module.finrank ℝ (C.flat (.inl l)).direction=2) →
    (∀ l,Module.finrank ℝ (C.flat (.inr l)).direction=1) →
    (Fintype.card P:ℝ)^2 ≤ ((Nat.factorial 4):ℝ)/((Nat.factorial 2)*2^2)*
      Fintype.card L₂*(Fintype.card L₁:ℝ)^2

/-- The three-family specialization of Yu–Zhao, Theorem 3.2. -/
def ColoredLinesEstimate : Prop :=
  ∀ (P : Type) (L : Fin 3→Type) [Fintype P] [∀ i,Fintype (L i)]
    (C : Joints.Configuration ℝ P ((i : Fin 3) × L i) 3),
    (∀ p i,(C.pick p i).1=i) → (Fintype.card P:ℝ)^2≤(Nat.factorial 3)*∏ i,(Fintype.card (L i):ℝ)

theorem question5_1_of_planes (planes : ThreePlanesEstimate) : Question5_1Bound (10/3) := by
  intro n H un
  obtain ⟨C,size⟩ := question5_1_configuration H un
  have h := planes _ _ C size
  norm_num [Nat.factorial] at h
  exact h

theorem question5_2_of_flats (flats : TwoLinesPlaneEstimate) : Question5_2Bound 3 := by
  intro n E₂ E₃ u₂ u₃
  obtain ⟨C,pick,line,plane⟩ := question5_2_configuration E₂ E₃ u₂ u₃
  have h := flats _ _ _ C pick line plane
  norm_num [Nat.factorial] at h
  exact h

theorem question5_3_of_multijoints (lines : ColoredLinesEstimate) (δ : ℕ) : Question5_3Bound δ 6 := by
  intro n R B G un rb rg bg
  obtain ⟨C,pick⟩ := projected_colors R B G un rb rg bg
  have bound := lines _ (fun i => ↥(palette R B G i)) C pick
  simpa [palette,Fin.prod_univ_succ,Nat.factorial,mul_assoc] using bound

end
end KKEntropy.Questions
