import Kakeya.Lines
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The odd-field almost Kakeya construction used in §4. -/

namespace Kakeya
open Finset
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

theorem card_squares (h : Odd (Fintype.card F)) :
    2 * Nat.card {x : F // IsSquare x} = Fintype.card F + 1 := by
  classical
  have hc : ringChar F ≠ 2 := fun he ↦ by
    have := Nat.odd_iff.mp h
    have := FiniteField.even_card_of_char_two he
    omega
  have H (a : F) : 2 * (if IsSquare a then (1:ℤ) else 0) =
      (quadraticChar F a + 1) + (if a=0 then 1 else 0) := by
    by_cases ha : a=0
    · simp [ha]
    · by_cases hs : IsSquare a
      · simp [ha,hs,(quadraticChar_one_iff_isSquare ha).mpr hs]
      · simp [ha,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl (fun a _ ↦ H a)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, quadraticChar_sum_zero hc] at hs
  have hZ : 2 * (((Finset.univ : Finset F).filter IsSquare).card : ℤ) = (Fintype.card F : ℤ) + 1 := by simpa using hs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast hZ

/-- At height t each horizontal coordinate runs through the squares translated by −(t/2)². -/
def oddAlmost (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin (n+1) → F) := by
  classical
  exact Finset.univ.filter fun x ↦ ∀ i : Fin n, IsSquare (x i.succ + (x 0 / 2)^2)

theorem oddAlmost_isAlmost (n : ℕ) (h : Odd (Fintype.card F)) :
    IsAlmostKakeya (n:=n) (↑(oddAlmost F n) : Set (Fin (n+1) → F)) := by
  classical
  have htwo : (2:F) ≠ 0 := Ring.two_ne_zero fun he ↦ by
    have := Nat.odd_iff.mp h
    have := FiniteField.even_card_of_char_two he
    omega
  intro b
  use Fin.cons 0 (fun i ↦ b i ^ 2)
  intro t
  simp only [Finset.mem_coe, oddAlmost, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  refine ⟨b i + t/2, ?_⟩
  simp only [linePoint, Fin.cons_succ, Fin.cons_zero, zero_add, mul_one]
  field_simp
  ring

private def oddAlmostEquiv (n : ℕ) : ↥(oddAlmost F n) ≃ F × (Fin n → {x : F // IsSquare x}) := by
  classical
  refine
    { toFun := fun x ↦ (x.val 0, fun i ↦ ⟨x.val i.succ + (x.val 0/2)^2,
        (Finset.mem_filter.mp x.property).2 i⟩)
      invFun := fun u ↦ ⟨Fin.cons u.1 (fun i ↦ (u.2 i).val - (u.1/2)^2), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simpa [oddAlmost] using (fun i ↦ (u.2 i).property)
  · intro x
    apply Subtype.ext
    funext i
    exact Fin.cases (by simp) (fun j ↦ by simp) i
  · rintro ⟨t,s⟩
    simp

theorem oddAlmost_card (n : ℕ) (h : Odd (Fintype.card F)) :
    (oddAlmost F n).card = Fintype.card F * ((Fintype.card F + 1)/2)^n := by
  classical
  have H := card_squares h
  have hs : Nat.card {x : F // IsSquare x} = (Fintype.card F+1)/2 := by omega
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi, ←hs] using
    Fintype.card_congr (oddAlmostEquiv (F:=F) n)

end
end Kakeya
