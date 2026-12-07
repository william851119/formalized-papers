import KInversions.StirlingSlotsBlocks

namespace KInversions.Stirling
variable {n k : ℕ} (σ : Stirling n k)

/-- The block that contains i starts at the last record at or before i. -/
theorem record_le_root {i j : Fin σ.word.length} (le : j ≤ i) (record : LeftMin σ.standardized j) :
    j ≤ σ.rootAt i := by
  by_contra! later
  have lt := record _ later
  have low := (σ.standardized_root i).trans_le (blockHead_le (π:=σ.standardized) le)
  exact low.not_gt lt

/-- Section 3's unique decomposition into maximal blocks. Every position
belongs to the block of a unique preceding record, and there is no intervening
record between that start and the position. -/
theorem unique_block_start (i : Fin σ.word.length) :
    ∃! r : Fin σ.word.length, r ≤ i ∧ LeftMin σ.standardized r ∧
      ∀ j : Fin σ.word.length, r < j → j ≤ i → ¬LeftMin σ.standardized j := by
  refine ⟨σ.rootAt i,⟨σ.rootAt_le i,σ.rootAt_record i,?_⟩,?_⟩
  · intro j lt le rec; exact lt.not_ge (σ.record_le_root le rec)
  · rintro r ⟨le,rec,norec⟩
    exact le_antisymm (σ.record_le_root le rec) (le_of_not_gt
      (fun lt => norec _ lt (σ.rootAt_le i) (σ.rootAt_record i)))

end KInversions.Stirling
