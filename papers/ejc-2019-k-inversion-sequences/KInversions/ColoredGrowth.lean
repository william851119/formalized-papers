import KInversions.InsertionSlots
import KInversions.BlockGaps
import KInversions.ColoredAsc

namespace KInversions
variable {n k : ℕ}

noncomputable def insertColored (hk : 0 < k) (B : BlockPerm n k) (s : GrowthSlot n k) :
    BlockPerm (n+1) k :=
  extendColored B s hk (blockGapPerm B.perm) (blockGapPerm_last _)

/-- Lemma 12 inserts the new maximum before a nonrecord value or at the end of
the block starting at a record value. Its color distinguishes occurrences.
The front slot is the only one that gives a new record. -/
noncomputable def coloredGrowth (n k : ℕ) (hk : 0 < k) :
    BlockPerm (n+1) k ≃ BlockPerm n k × GrowthSlot n k :=
  (Equiv.ofBijective (fun p : BlockPerm n k × GrowthSlot n k => insertColored hk p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨extendColored_injective hk blockGapPerm blockGapPerm_last, growth_card n k hk⟩)).symm

@[simp] theorem coloredGrowth_insert (hk : 0 < k) (B : BlockPerm n k) (s : GrowthSlot n k) :
    (coloredGrowth n k hk).symm (B,s) = insertColored hk B s := rfl

theorem coloredGrowth_record_old (hk : 0 < k) (B : BlockPerm n k) (s : GrowthSlot n k) (v : Fin n) :
    v.castSucc ∈ permRecordValues ((coloredGrowth n k hk).symm (B,s)).perm ↔
      v ∈ permRecordValues B.perm := by
  let r := slotGap B.perm (blockGapPerm B.perm) s
  change v.castSucc ∈ permRecordValues (insertLargest B.perm r) ↔ _
  let j := B.perm.symm v
  have e : B.perm j = v := B.perm.apply_symm_apply _
  rw [←e, ←insertLargest_old B.perm r j, mem_permRecordValues, mem_permRecordValues]
  exact insertLargest_old_record ..

theorem coloredGrowth_record_new (hk : 0 < k) (B : BlockPerm n k) (s : GrowthSlot n k) :
    Fin.last n ∈ permRecordValues ((coloredGrowth n k hk).symm (B,s)).perm ↔ s=none := by
  let r := slotGap B.perm (blockGapPerm B.perm) s
  change _ ∈ permRecordValues (insertLargest B.perm r) ↔ _
  rw [←insertLargest_at B.perm r, mem_permRecordValues, insertLargest_new_record]
  exact slotGap_zero B.perm _ (blockGapPerm_last _) s

private theorem nonrecord_gap (B : BlockPerm n k) (s : GrowthSlot n k) (j : Fin n)
    (h : ¬LeftMin B.perm j) :
    slotGap B.perm (blockGapPerm B.perm) s = j.castSucc ↔ ∃ c : Fin k, s=some (B.perm j,c) := by
  rw [←blockGapPerm_nonrecord B.perm j h]
  cases s with
  | none =>
    constructor
    · intro eq
      exact False.elim ((Fin.castSucc_lt_last j).ne' ((blockGapPerm B.perm).injective eq))
    · rintro ⟨c,eq⟩
      cases eq
  | some pair =>
    obtain ⟨v,c⟩ := pair
    simp [slotGap, B.perm.symm_apply_eq]

theorem coloredGrowth_asc_old (hk : 0 < k) (B : BlockPerm n k) (s : GrowthSlot n k) (v : Fin n) :
    v.castSucc ∈ permAscValues ((coloredGrowth n k hk).symm (B,s)).perm ↔
      v ∈ permAscValues B.perm ∧ ∀ c : Fin k, s ≠ some (v,c) := by
  let r := slotGap B.perm (blockGapPerm B.perm) s
  let j := B.perm.symm v
  have e : B.perm j = v := B.perm.apply_symm_apply _
  change v.castSucc ∈ permAscValues (insertLargest B.perm r) ↔ _
  rw [←e, insertLargest_old_asc, and_congr_right_iff]
  intro asc
  have nr : ¬LeftMin B.perm j := fun h => record_not_ascValue _ j h asc
  exact (not_congr (nonrecord_gap B s j nr)).trans not_exists

theorem coloredGrowth_asc_new (hk : 0 < k) (B : BlockPerm n k) (s : GrowthSlot n k) :
    Fin.last n ∈ permAscValues ((coloredGrowth n k hk).symm (B,s)).perm ↔ s.isSome = true := by
  let r := slotGap B.perm (blockGapPerm B.perm) s
  change Fin.last n ∈ permAscValues (insertLargest B.perm r) ↔ _
  rw [insertLargest_new_asc]
  change slotGap B.perm (blockGapPerm B.perm) s ≠ 0 ↔ _
  rw [ne_eq, not_congr (slotGap_zero B.perm _ (blockGapPerm_last B.perm) s)]
  cases s <;> simp

end KInversions
