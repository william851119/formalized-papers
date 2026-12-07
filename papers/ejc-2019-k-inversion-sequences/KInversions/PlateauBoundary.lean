import KInversions.StirlingBijection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace KInversions
open Finset

/-- The upper bound on the first equal letter printed on journal page 15,
requiring that the preceding letter actually belongs to the word. -/
def PrintedPlateau (n k : ℕ) (w : List ℕ) (v : ℕ) : Prop :=
  ∃ (l r : List ℕ) (a : ℕ), a < v ∧ w = l ++ a :: (List.replicate k v ++ r) ∧
    l.length + 2 ≤ (n-1)*k

noncomputable def printedPlateaus {n k} (w : Stirling n k) : Finset (Fin n) := by
  classical exact univ.filter fun v => PrintedPlateau n k w.word v.val

theorem printedPlateaus_subset {n k} (w : Stirling n k) :
    printedPlateaus w ⊆ stirAscPlateauValues w := by
  classical
  intro v hv
  obtain ⟨l,r,a,lt,eq,_⟩ := (mem_filter.mp hv).2
  exact mem_stirAscPlateauValues.mpr ⟨l,r,a,lt,eq⟩

/-- The source's word 1122, with its letters numbered from zero in Lean. -/
private def terminalWord : Stirling 2 2 where
  word := [0,0,1,1]
  bounded := by simp
  count i := by fin_cases i <;> decide
  nested a b ab := by
    intro bad
    have hb := bad.subset (by simp : b ∈ [b,a,b])
    simp at hb
    rcases hb with e|e <;> subst b
    · omega
    · have : a=0 := by omega
      subst a
      revert bad
      decide

private theorem terminal_strict :
    (printedPlateaus terminalWord).card < (stirAscPlateauValues terminalWord).card := by
  classical
  apply card_lt_card
  apply ssubset_iff_of_subset (printedPlateaus_subset terminalWord) |>.mpr
  refine ⟨1, ?_, ?_⟩
  · apply mem_stirAscPlateauValues.mpr
    exact ⟨[0],[],0,by decide,rfl⟩
  · intro h
    obtain ⟨l,r,a,lt,eq,bound⟩ := (mem_filter.mp h).2
    have nil : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    change [0,0,1,1] = [] ++ a :: (List.replicate 2 1 ++ r) at eq
    simp at eq

/-- With the printed upper endpoint, the total number of plateaus already differs
on the three words of order two, changing the first moment of their distribution. -/
theorem printed_plateau_total_lt :
    (∑ σ : Stirling 2 2, (printedPlateaus σ).card) <
      ∑ σ : Stirling 2 2, (stirAscPlateauValues σ).card := by
  classical
  apply sum_lt_sum (fun σ _ => card_le_card (printedPlateaus_subset σ))
  exact ⟨terminalWord, mem_univ _, terminal_strict⟩

/-- The literal index range cannot support the bijection in Theorem 14. -/
def PrintedTheorem14 : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k → ∃ e : Stirling n k ≃ InvSeq n k,
    ∀ σ, (printedPlateaus σ).card = (invAscSet (e σ)).card

theorem not_printedTheorem14 : ¬ PrintedTheorem14 := by
  rintro h
  obtain ⟨e, he⟩ := h 2 2 (by decide) (by decide)
  have a := Fintype.sum_equiv e (fun σ => (printedPlateaus σ).card)
    (fun x => (invAscSet x).card) he
  have b := Fintype.sum_equiv (stirlingPsi (n:=2) (k:=2) (by decide))
    (fun σ => (stirAscPlateauValues σ).card) (fun x => (invAscSet x).card) (theorem14 (by decide))
  exact printed_plateau_total_lt.ne (a.trans b.symm)

/-- Lemma 12 with the printed upper bound and the usual left-to-right records. -/
def PrintedLemma12 : Prop :=
  ∀ (n k : ℕ), 0<n → 0<k → ∃ f : Stirling n k ≃ BlockPerm n k, ∀ σ,
    stirRecordValues σ = permRecordValues (f σ).perm ∧
    printedPlateaus σ = permAscValues (f σ).perm

theorem not_printedLemma12 : ¬ PrintedLemma12 := by
  intro h
  obtain ⟨e,he⟩ := h 2 2 (by decide) (by decide)
  let f (B : BlockPerm 2 2) := (permAscValues B.perm).card
  have a := Fintype.sum_equiv e (fun σ => (printedPlateaus σ).card) f
    (fun σ => congrArg Finset.card (he σ).2)
  have b := Fintype.sum_equiv (stirlingPhi 2 (by decide) 2)
    (fun σ => (stirAscPlateauValues σ).card) f
    (fun σ => congrArg Finset.card (lemma12 (by decide) σ).2)
  exact printed_plateau_total_lt.ne (a.trans b.symm)

/-- Even the evaluated enumerator in Corollary 15 detects the missing endpoint. -/
def PrintedCorollary15 : Prop :=
  ∀ (n k : ℕ), 0<n → 0<k → ∀ x : ℕ,
    (∑ σ : Stirling n k, x^(printedPlateaus σ).card) =
      ∑ e : InvSeq n k, x^(invAscSet e).card

theorem not_printedCorollary15 : ¬ PrintedCorollary15 := by
  intro h
  have strict : (∑ σ : Stirling 2 2, 2^(printedPlateaus σ).card)
      < ∑ σ : Stirling 2 2, (2:ℕ)^(stirAscPlateauValues σ).card := by
    apply sum_lt_sum (fun σ _ => Nat.pow_le_pow_right (by decide) (card_le_card (printedPlateaus_subset σ)))
    exact ⟨terminalWord,mem_univ _,Nat.pow_lt_pow_right (by decide) terminal_strict⟩
  rw [corollary15 (by decide)] at strict
  exact strict.ne (h 2 2 (by decide) (by decide) 2)

end KInversions
