import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

namespace Oddtown
open Finset

/-- Nonzero set sizes and zero pairwise intersection sizes modulo ℓ. -/
def IsOddtown {α : Type*} [DecidableEq α] (ℓ : ℕ) (F : Finset (Finset α)) : Prop :=
  (∀ A∈F, ¬ℓ∣A.card) ∧ ∀ A∈F, ∀ B∈F, A≠B → ℓ∣(A∩B).card

/-- The maximum size over all Oddtowns on n labeled elements. -/
noncomputable def maxSize (ℓ n : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Finset (Fin n)))).filter (IsOddtown ℓ)).sup card

theorem le_maxSize {ℓ n : ℕ} {F : Finset (Finset (Fin n))} (h : IsOddtown ℓ F) :
    F.card ≤ maxSize ℓ n := by
  classical
  exact le_sup (b:=F) (f:=card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem exists_maxSize (ℓ n : ℕ) :
    ∃ F : Finset (Finset (Fin n)), IsOddtown ℓ F ∧ F.card=maxSize ℓ n := by
  classical
  let S := (univ : Finset (Finset (Finset (Fin n)))).filter (IsOddtown ℓ)
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [IsOddtown]⟩⟩
  obtain ⟨F,hF,big⟩ := S.exists_max_image card ne
  exact ⟨F,(mem_filter.mp hF).2,(le_maxSize (mem_filter.mp hF).2).antisymm (Finset.sup_le big)⟩

def indicator (K : Type*) [Zero K] [One K] {α : Type*} [DecidableEq α]
    (A : Finset α) (x : α) : K := if x∈A then 1 else 0

noncomputable def log₂ (x : ℝ) : ℝ := Real.logb 2 x

end Oddtown
