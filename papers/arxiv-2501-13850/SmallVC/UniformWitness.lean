import SmallVC.Basic

namespace SmallVC
open Finset

variable {α : Type*} [DecidableEq α]

/-- The hypothesis of Conjecture 1.5. Each member admits a missing trace
of the same prescribed size. -/
def UniformWitness (F : Finset (Finset α)) (s : ℕ) : Prop :=
  ∀ A ∈ F, ∃ W, Missing F A W ∧ W.card = s

theorem UniformWitness.select {F : Finset (Finset α)} {s : ℕ} (h : UniformWitness F s) :
    ∃ B : Finset α → Finset α, ∀ A ∈ F, Missing F A (B A) ∧ (B A).card = s := by
  classical
  exact ⟨fun A => if ha : A∈F then (h A ha).choose else ∅,
    fun A ha => by simpa only [dif_pos ha] using (h A ha).choose_spec⟩

end SmallVC
