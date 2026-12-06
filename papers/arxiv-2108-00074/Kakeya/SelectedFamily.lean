import Kakeya.SelectedLines
import Mathlib.Tactic.LinearCombination

namespace Kakeya
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

def selectedLine (base : (Fin n → F) → Fin (n+1) → F) (b : Fin n → F) : Set (Fin (n+1) → F) :=
  Set.range (linePoint (base b) (Fin.cons 1 b))

omit [Fintype F] in
theorem selectedLine_injective (base : (Fin n → F) → Fin (n+1) → F) :
    Function.Injective (selectedLine base) := by
  intro b c eq
  have mem (t : F) : linePoint (base b) (Fin.cons 1 b) t ∈ selectedLine base c := by
    rw [← eq]
    exact ⟨t,rfl⟩
  obtain ⟨u,hu⟩ := mem 0
  obtain ⟨v,hv⟩ := mem 1
  have h0 := congrFun hu 0
  have h1 := congrFun hv 0
  simp [linePoint] at h0 h1
  have diff : v-u=1 := by linear_combination h1-h0
  funext i
  have hu' := congrFun hu i.succ
  have hv' := congrFun hv i.succ
  simp [linePoint] at hu' hv'
  linear_combination hu'-hv'+(c i)*diff

/-- The number of distinct lines selected, one as a point set in each normalized direction. -/
theorem selected_line_count (base : (Fin n → F) → Fin (n+1) → F) :
    Nat.card (Set.range (selectedLine base)) = Fintype.card F^n := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (selectedLine_injective base)),Nat.card_eq_fintype_card]
  simp

end
end Kakeya
