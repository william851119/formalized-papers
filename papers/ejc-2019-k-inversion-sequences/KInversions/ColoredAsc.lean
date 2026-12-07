import KInversions.ColoredInsertion

namespace KInversions
variable {n : ℕ}

private theorem adjacent_after_insert (r : Fin (n+1)) (i j : Fin n) :
    (r.succAbove j).val=(r.succAbove i).val+1 ↔ j.val=i.val+1 ∧ r≠j.castSucc := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,ne_eq,Fin.ext_iff]
  split_ifs <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega

/-- Inserting the new largest letter erases an old ascent value exactly when
the new letter occupies the gap immediately preceding that value. -/
theorem insertLargest_old_asc (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (j : Fin n) :
    (π j).castSucc ∈ permAscValues (insertLargest π r) ↔
      π j ∈ permAscValues π ∧ r≠j.castSucc := by
  rw [←insertLargest_old π r j,mem_permAscValues,mem_permAscValues]
  constructor
  · rintro ⟨w,adj,lt⟩
    by_cases eq : w=r
    · rw [eq,insertLargest_at,insertLargest_old] at lt
      exact ((Fin.le_last _).not_gt lt).elim
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq eq
    obtain ⟨old,hgap⟩ := (adjacent_after_insert _ _ _).mp adj
    exact ⟨⟨i,old,by simpa only [insertLargest_old,Fin.castSucc_lt_castSucc_iff] using lt⟩,hgap⟩
  · rintro ⟨⟨i,old,lt⟩,hgap⟩
    exact ⟨r.succAbove i,(adjacent_after_insert _ _ _).mpr ⟨old,hgap⟩,by simpa using lt⟩

/-- The newly inserted largest value is an ascent value in every gap except
the front one. -/
theorem insertLargest_new_asc (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    Fin.last n ∈ permAscValues (insertLargest π r) ↔ r≠0 := by
  rw [← insertLargest_at π r,mem_permAscValues]
  constructor
  · rintro ⟨i,adj,_⟩ eq
    rw [eq,Fin.val_zero] at adj
    omega
  · intro notZero
    have positive := Fin.pos_iff_ne_zero.mpr notZero
    let i : Fin (n+1) := ⟨r.val-1,by have := r.isLt; omega⟩
    have adj : r.val=i.val+1 := by change r.val=r.val-1+1; change 0<r.val at positive; omega
    have ne : i≠r := by intro eq; rw [eq] at adj; omega
    have diff := (insertLargest π r).injective.ne ne
    rw [insertLargest_at] at diff ⊢
    exact ⟨i,adj,lt_of_le_of_ne (Fin.le_last _) diff⟩

end KInversions
