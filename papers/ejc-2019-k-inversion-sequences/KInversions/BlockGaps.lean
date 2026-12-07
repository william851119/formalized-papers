import KInversions.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.SuccPred

namespace KInversions
open Finset
variable {n : ℕ}

/-- Gaps before left-to-right minima, together with the final gap. -/
def BlockBoundary (π : Equiv.Perm (Fin n)) (u : Fin (n+1)) : Prop :=
  u = Fin.last n ∨ ∃ i : Fin n, u = i.castSucc ∧ LeftMin π i

@[simp] theorem blockBoundary_castSucc (π : Equiv.Perm (Fin n)) (i : Fin n) :
    BlockBoundary π i.castSucc ↔ LeftMin π i := by
  constructor
  · rintro (h|⟨j,h,record⟩)
    · exact (i.castSucc_lt_last.ne h).elim
    · exact Fin.castSucc_injective _ h ▸ record
  · exact fun h => Or.inr ⟨i,rfl,h⟩

private noncomputable def later (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin (n+1)) := by
  classical
  exact univ.filter (fun u => i.castSucc < u ∧ BlockBoundary π u)

private theorem later_nonempty (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (later π i).Nonempty := by
  classical
  refine ⟨Fin.last n, ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,i.castSucc_lt_last,Or.inl rfl⟩

private noncomputable def nextBoundary (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin (n+1) :=
  (later π i).min' (later_nonempty π i)

private theorem next_spec (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsLeast {u | i.castSucc < u ∧ BlockBoundary π u} (nextBoundary π i) := by
  classical
  constructor
  · exact (mem_filter.mp (min'_mem _ (later_nonempty π i))).2
  · intro u hu
    exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hu⟩)

private noncomputable def oldGap (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin (n+1) := by
  classical
  exact if LeftMin π i then nextBoundary π i else i.castSucc

private theorem oldGap_ne_zero (π : Equiv.Perm (Fin n)) (i : Fin n) : oldGap π i ≠ 0 := by
  classical
  by_cases h : LeftMin π i
  · simpa [oldGap,h] using (lt_of_le_of_lt (Fin.zero_le i.castSucc) (next_spec π i).1.1).ne'
  · rw [oldGap,if_neg h]
    intro e
    apply h
    intro j hj
    have v : i.val = 0 := congrArg Fin.val e
    exact False.elim (by change j.val < i.val at hj; omega)

private theorem oldGap_injective (π : Equiv.Perm (Fin n)) : Function.Injective (oldGap π) := by
  classical
  have increasing {i j : Fin n} (hi : LeftMin π i) (hj : LeftMin π j) (lt : i<j) :
      oldGap π i < oldGap π j := by
    simp only [oldGap,if_pos hi,if_pos hj]
    exact lt_of_le_of_lt ((next_spec π i).2 ⟨lt,(blockBoundary_castSucc π j).mpr hj⟩)
      (next_spec π j).1.1
  have separate {i j : Fin n} (hi : LeftMin π i) (hj : ¬ LeftMin π j) :
      oldGap π i ≠ oldGap π j := by
    simp only [oldGap,if_pos hi,if_neg hj]
    intro e
    exact hj ((blockBoundary_castSucc π j).mp (e ▸ (next_spec π i).1.2))
  intro i j e
  by_cases hi : LeftMin π i <;> by_cases hj : LeftMin π j
  · rcases lt_trichotomy i j with h|h|h
    · exact ((increasing hi hj h).ne e).elim
    · exact h
    · exact ((increasing hj hi h).ne e.symm).elim
  · exact (separate hi hj e).elim
  · exact (separate hj hi e.symm).elim
  · exact Fin.castSucc_injective _ (by simpa [oldGap,hi,hj] using e)

private noncomputable def gapMap (π : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases 0 (oldGap π)

private theorem gapMap_injective (π : Equiv.Perm (Fin n)) : Function.Injective (gapMap π) := by
  intro u v
  cases u using Fin.lastCases <;> cases v using Fin.lastCases
  · exact fun _ => rfl
  · simpa [gapMap] using fun j => False.elim ((oldGap_ne_zero π _) j.symm)
  · simpa [gapMap] using fun j => False.elim ((oldGap_ne_zero π _) j)
  · intro e
    exact congrArg Fin.castSucc (oldGap_injective π (by simpa [gapMap] using e))

/-- The gap permutation rotates the ordered block boundaries and fixes every
interior gap. The terminal boundary returns to the beginning of the word. -/
noncomputable def blockGapPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (gapMap π) (gapMap_injective π).bijective_of_finite

@[simp] theorem blockGapPerm_last (π : Equiv.Perm (Fin n)) :
    blockGapPerm π (Fin.last n) = 0 := by simp [blockGapPerm,gapMap]

theorem blockGapPerm_nonrecord (π : Equiv.Perm (Fin n)) (i : Fin n) (hi : ¬ LeftMin π i) :
    blockGapPerm π i.castSucc = i.castSucc := by simp [blockGapPerm,gapMap,oldGap,hi]

/-- The end of the block starting at a record is the first strictly later
boundary. This also covers the last block of the word. -/
theorem blockGapPerm_next (π : Equiv.Perm (Fin n)) (i : Fin n) (hi : LeftMin π i) :
    IsLeast {u | i.castSucc < u ∧ BlockBoundary π u} (blockGapPerm π i.castSucc) := by
  simpa [blockGapPerm,gapMap,oldGap,hi] using next_spec π i

theorem blockGapPerm_boundary (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hi : LeftMin π i) (hj : ¬ LeftMin π j) : blockGapPerm π i.castSucc ≠ j.castSucc := by
  intro e
  exact hj ((blockBoundary_castSucc π j).mp (e ▸ (blockGapPerm_next π i hi).1.2))

end KInversions
