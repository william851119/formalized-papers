import KInversions.StirlingStatistics
import KInversions.StirlingSlots

namespace KInversions

/-- Remove the maximum and identify its original gap with the corresponding
letter and color, using the three block cases in the proof of Lemma 12. -/
noncomputable def stirlingGrowth (n k : ℕ) (hk : 0<k) :
    Stirling (n+1) k ≃ Stirling n k × Option (Fin n × Fin k) :=
  (stirGapGrowth n k hk).trans (Equiv.sigmaEquivProdOfEquiv (fun σ => sourceSlots σ hk))

private theorem growth_back {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k)) :
    (stirlingGrowth n k hk).symm (σ,s)=stirInsert σ ((sourceSlots σ hk).symm s) := rfl

private theorem front_iff {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k)) :
    ((sourceSlots σ hk).symm s).val=0 ↔ s=none := by
  have eq : ((sourceSlots σ hk).symm s).val=0 ↔ (sourceSlots σ hk).symm s=0 :=
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  rw [eq,Equiv.symm_apply_eq,sourceSlots_zero]

theorem stirlingGrowth_record_old {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k))
    (b : Fin n) :
    b.castSucc∈stirRecordValues ((stirlingGrowth n k hk).symm (σ,s)) ↔ b∈stirRecordValues σ := by
  simpa only [growth_back,mem_stirRecordValues,Fin.val_castSucc] using
    insert_old_record σ ((sourceSlots σ hk).symm s) b

theorem stirlingGrowth_record_new {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k)) :
    Fin.last n∈stirRecordValues ((stirlingGrowth n k hk).symm (σ,s)) ↔ s=none := by
  simp only [growth_back,mem_stirRecordValues,Fin.val_last,insert_max_record hk,front_iff]

theorem stirlingGrowth_asc_old {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k))
    (b : Fin n) : b.castSucc∈stirAscPlateauValues ((stirlingGrowth n k hk).symm (σ,s)) ↔
      b∈stirAscPlateauValues σ ∧ ∀ c : Fin k,s≠some (b,c) := by
  simp only [growth_back,mem_stirAscPlateauValues,Fin.val_castSucc,insert_old_plateau hk]
  apply and_congr_right
  intro h
  rw [ne_eq,sourceSlots_plateau σ hk b h,Equiv.apply_symm_apply,not_exists]

theorem stirlingGrowth_asc_new {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k)) :
    Fin.last n∈stirAscPlateauValues ((stirlingGrowth n k hk).symm (σ,s)) ↔ s.isSome=true := by
  simp only [growth_back,mem_stirAscPlateauValues,Fin.val_last,insert_max_plateau hk,ne_eq,front_iff]
  cases s <;> simp

end KInversions
