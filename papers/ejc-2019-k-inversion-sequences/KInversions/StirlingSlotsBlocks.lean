import KInversions.StirlingSlotsWords

namespace KInversions.Stirling
variable {n k : ℕ} (σ : Stirling n k)

/-- Position of the first letter in the block containing i. -/
noncomputable def rootAt (i : Fin σ.word.length) : Fin σ.word.length :=
  σ.standardized.symm (blockHead σ.standardized i)

@[simp] theorem standardized_root (i : Fin σ.word.length) :
    σ.standardized (σ.rootAt i)=blockHead σ.standardized i := σ.standardized.apply_symm_apply _

theorem rootAt_le (i : Fin σ.word.length) : σ.rootAt i≤ i := by
  obtain ⟨j,hj,eq⟩ := blockHead_attained σ.standardized i
  have same := σ.standardized.injective (eq.trans (σ.standardized_root i).symm)
  exact same ▸ hj

theorem rootAt_record (i : Fin σ.word.length) : LeftMin σ.standardized (σ.rootAt i) := by
  apply leftMin_iff_head.mpr
  exact (σ.standardized_root i).trans (blockHead_is_head σ.standardized i).symm

theorem rootAt_wordRecord (i : Fin σ.word.length) : WordRecord σ.word (σ.letterAt (σ.rootAt i)).val :=
  (σ.record_iff _).mpr ⟨_,rfl,σ.rootAt_record i⟩

theorem record_iff_root (j : Fin σ.word.length) :
    WordRecord σ.word (σ.letterAt j).val ↔ σ.letterAt j=σ.letterAt (σ.rootAt j) := by
  constructor
  · intro rec
    obtain ⟨m,first,hm⟩ := (σ.record_iff _).mp rec
    by_contra different
    let r := σ.rootAt j
    have rle : σ.standardized r≤σ.standardized j := (σ.standardized_root j).le.trans (blockHead_le le_rfl)
    have smaller : σ.letterAt r<σ.letterAt j := lt_of_le_of_ne
      (le_of_not_gt (fun h => rle.not_gt (σ.standardized_lt_letter h))) (Ne.symm different)
    have earlier : m<r := by
      by_contra! late
      rcases late.eq_or_lt with eq|lt
      · have equal : σ.letterAt r=σ.letterAt j := (congrArg σ.letterAt eq).trans first
        exact smaller.ne equal
      · have strict := (σ.ordinary_record_at m).mp hm r lt
        rw [first] at strict
        exact lt_asymm strict smaller
    have after : r<j := lt_of_le_of_ne (σ.rootAt_le j) (fun eq => smaller.ne (congrArg _ eq))
    have sorted : [m,r,j].Pairwise (· < ·) := by simp [earlier,after,earlier.trans after]
    have bad := List.map_getElem_sublist (l:=σ.word) sorted
    have p : σ.word[m.val]=(σ.letterAt j).val := congrArg Fin.val first
    change [σ.word[m.val],σ.word[r.val],σ.word[j.val]].Sublist σ.word at bad
    rw [p] at bad
    exact σ.nested (σ.letterAt r).val (σ.letterAt j).val smaller bad
  · intro eq
    rw [eq]
    exact σ.rootAt_wordRecord j

/-- The positive gap after i is attached to the following letter of i's
block. The gap at the end of the block returns to its first letter. -/
noncomputable def rotatePositions : Equiv.Perm (Fin σ.word.length) :=
  (σ.standardized.trans ((foataEquiv _).symm σ.standardized)).trans σ.standardized.symm

theorem rotate_formula (i : Fin σ.word.length) :
    σ.rotatePositions i =
      if h : i.val+1<σ.word.length then
        let j : Fin σ.word.length := ⟨i.val+1,h⟩
        if blockHead σ.standardized j=blockHead σ.standardized i then j else σ.rootAt i
      else σ.rootAt i := by
  classical
  change σ.standardized.symm (((foataEquiv _).symm σ.standardized) (σ.standardized i))=_
  rw [foata_inverse_step,Foata.closeStep]
  simp only [Equiv.symm_apply_apply,headOfValue_apply]
  split_ifs <;> simp_all [rootAt]

theorem rotate_internal {i j : Fin σ.word.length} (adj : j.val=i.val+1)
    (h : ¬LeftMin σ.standardized j) : σ.rotatePositions i=j := by
  have fit := adj.symm.trans_lt j.isLt
  have eq : blockHead σ.standardized j=blockHead σ.standardized i := by
    by_contra ne
    exact h (adjacent_change adj (Ne.symm ne)).1
  rw [σ.rotate_formula,dif_pos fit]
  change (if blockHead σ.standardized ⟨i.val+1,fit⟩=_ then _ else _) = _
  rw [show (⟨i.val+1,fit⟩:Fin σ.word.length)=j from Fin.ext adj.symm,if_pos eq]

theorem rotate_end (i : Fin σ.word.length)
    (endBlock : ∀ j : Fin σ.word.length, j.val=i.val+1 → LeftMin σ.standardized j) :
    σ.rotatePositions i=σ.rootAt i := by
  rw [σ.rotate_formula]
  split
  · rename_i fit
    let j : Fin σ.word.length := ⟨i.val+1,fit⟩
    have record := endBlock j rfl
    have low : σ.standardized j<blockHead σ.standardized i := by
      obtain ⟨a,ha,eq⟩ := blockHead_attained σ.standardized i
      exact (record a (ha.trans_lt (by change i.val< i.val+1; omega))).trans_eq eq
    have neq : blockHead σ.standardized j≠blockHead σ.standardized i := by
      rw [←leftMin_iff_head.mp record]
      exact low.ne
    exact if_neg neq
  · rfl

end KInversions.Stirling
