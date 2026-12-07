import KInversions.StirlingSlotsBlocks

namespace KInversions
variable {n k : ℕ}

namespace Stirling

/-- Only the copies of a block's first letter use descending occurrence colors. -/
noncomputable def occurrenceColor (σ : Stirling n k) (b : Fin n) (j : Fin k) : Fin k := by
  classical exact if WordRecord σ.word b.val then j.rev else j

private theorem color_involutive (σ : Stirling n k) (b : Fin n) (j : Fin k) :
    σ.occurrenceColor b (σ.occurrenceColor b j)=j := by
  classical unfold occurrenceColor; split_ifs <;> simp

noncomputable def recolor (σ : Stirling n k) : Equiv.Perm (Fin n × Fin k) where
  toFun z := (z.1,σ.occurrenceColor z.1 z.2)
  invFun z := (z.1,σ.occurrenceColor z.1 z.2)
  left_inv z := Prod.ext rfl (σ.color_involutive z.1 z.2)
  right_inv z := Prod.ext rfl (σ.color_involutive z.1 z.2)

end Stirling

/-- Source slots in the induction for Lemma 12. The front gap is separate.
A positive gap first rotates inside its left-minimum block, then takes the
letter and occurrence color at its resulting position. -/
noncomputable def sourceSlots (σ : Stirling n k) (_hk : 0<k) :
    Fin (σ.word.length+1) ≃ Option (Fin n × Fin k) :=
  (finSuccEquiv _).trans (Equiv.optionCongr ((σ.rotatePositions.trans σ.occurrenceEquiv).trans σ.recolor))

@[simp] theorem sourceSlots_zero (σ : Stirling n k) (hk : 0<k) : sourceSlots σ hk 0=none := by
  simp [sourceSlots]

theorem sourceSlots_succ (σ : Stirling n k) (hk : 0<k) (i : Fin σ.word.length) :
    sourceSlots σ hk i.succ =
      some (σ.letterAt (σ.rotatePositions i),σ.occurrenceColor (σ.letterAt (σ.rotatePositions i))
        (σ.labelAt (σ.rotatePositions i)).2) := by
  simp only [sourceSlots,Equiv.trans_apply,finSuccEquiv_succ,Equiv.optionCongr_apply,Option.map_some]
  rfl

/-- Case 1: the end of the block uses the highest color on its first letter. -/
theorem sourceSlots_end (σ : Stirling n k) (hk : 0<k) (i : Fin σ.word.length)
    (endBlock : ∀ j : Fin σ.word.length,j.val=i.val+1 → LeftMin σ.standardized j) :
    sourceSlots σ hk i.succ=some (σ.letterAt (σ.rootAt i),⟨k-1,by omega⟩) := by
  classical
  rw [sourceSlots_succ,σ.rotate_end i endBlock]
  have headRecord := σ.rootAt_wordRecord i
  simp only [Stirling.occurrenceColor,if_pos headRecord,Option.some.injEq,Prod.mk.injEq,true_and]
  apply Fin.ext
  rw [Fin.val_rev]
  change k-(σ.priorCount (σ.rootAt i)+1)=k-1
  rw [σ.record_count_zero _ (σ.rootAt_record i)]

/-- Case 2: immediately before the p-th copy of the block's first letter,
the zero-based color is k-p. -/
theorem sourceSlots_inner_root (σ : Stirling n k) (hk : 0<k) (i j : Fin σ.word.length)
    (adj : j.val=i.val+1) (inside : ¬LeftMin σ.standardized j)
    (root : σ.letterAt j=σ.letterAt (σ.rootAt j)) :
    sourceSlots σ hk i.succ=some (σ.letterAt j,(σ.labelAt j).2.rev) := by
  classical
  rw [sourceSlots_succ,σ.rotate_internal adj inside]
  simp [Stirling.occurrenceColor,(σ.record_iff_root j).mpr root]

/-- Case 3: immediately before the p-th copy of any other letter,
the zero-based color is p-1. -/
theorem sourceSlots_inner_other (σ : Stirling n k) (hk : 0<k) (i j : Fin σ.word.length)
    (adj : j.val=i.val+1) (inside : ¬LeftMin σ.standardized j)
    (other : σ.letterAt j≠σ.letterAt (σ.rootAt j)) :
    sourceSlots σ hk i.succ=some (σ.letterAt j,(σ.labelAt j).2) := by
  classical
  rw [sourceSlots_succ,σ.rotate_internal adj inside]
  have hno : ¬WordRecord σ.word (σ.letterAt j).val := fun h => other ((σ.record_iff_root j).mp h)
  simp [Stirling.occurrenceColor,hno]

/-- An existing plateau letter is targeted by exactly the gaps immediately
before its occurrences. This tests whether inserting a new maximal run breaks
that plateau, including insertion before its first copy. -/
theorem sourceSlots_plateau (σ : Stirling n k) (hk : 0<k) (b : Fin n)
    (plateau : WordPlateau k σ.word b.val) (g : Fin (σ.word.length+1)) :
    (σ.word.drop g.val).head?=some b.val ↔ ∃ c : Fin k, sourceSlots σ hk g=some (b,c) := by
  classical
  have notRecord := σ.plateau_not_record b plateau
  have recAt (j : Fin σ.word.length) (hj : LeftMin σ.standardized j) : σ.letterAt j≠b :=
    fun e => notRecord ((σ.record_iff b).mpr ⟨j,e,hj⟩)
  cases g using Fin.cases with
  | zero =>
    simp only [sourceSlots_zero,reduceCtorEq,exists_false,iff_false]
    by_cases empty : σ.word.length=0
    · have nil := List.length_eq_zero_iff.mp empty
      simp [nil]
    · let j : Fin σ.word.length := ⟨0,Nat.pos_of_ne_zero empty⟩
      have least : LeftMin σ.standardized j := fun a lt => by have : a.val<0 := lt; omega
      rw [List.head?_drop,Fin.val_zero,List.getElem?_eq_getElem (show 0<σ.word.length from j.isLt),Option.some.injEq]
      exact fun e => recAt _ least (Fin.ext e)
  | succ i =>
    by_cases fit : i.val+1<σ.word.length
    · let j : Fin σ.word.length := ⟨i.val+1,fit⟩
      have next : (σ.word.drop i.succ.val).head?=some (σ.letterAt j).val := by
        rw [List.head?_drop,Fin.val_succ,List.getElem?_eq_getElem fit]; rfl
      rw [next,Option.some.injEq]
      by_cases record : LeftMin σ.standardized j
      · have endBlock (v : Fin σ.word.length) (eq : v.val=i.val+1) : LeftMin σ.standardized v :=
          (show v=j from Fin.ext eq) ▸ record
        rw [sourceSlots_end σ hk i endBlock]
        exact iff_of_false (fun h => recAt _ record (Fin.ext h)) (by
          rintro ⟨c,eq⟩
          have e := congrArg Prod.fst (Option.some.inj eq)
          exact recAt _ (σ.rootAt_record i) e)
      · rw [sourceSlots_succ,σ.rotate_internal (j:=j) rfl record]
        constructor
        · intro eq; exact ⟨_,by rw [Fin.ext eq]⟩
        · rintro ⟨c,eq⟩
          exact congrArg (fun z : Fin n × Fin k => z.1.val) (Option.some.inj eq)
    · have endBlock (j : Fin σ.word.length) (eq : j.val=i.val+1) : LeftMin σ.standardized j :=
        (fit (eq.symm.trans_lt j.isLt)).elim
      rw [List.head?_drop,Fin.val_succ,List.getElem?_eq_none (Nat.le_of_not_gt fit),sourceSlots_end σ hk i endBlock]
      exact iff_of_false (by simp) (by
        rintro ⟨c,eq⟩
        exact recAt _ (σ.rootAt_record i) (congrArg Prod.fst (Option.some.inj eq)))

end KInversions
