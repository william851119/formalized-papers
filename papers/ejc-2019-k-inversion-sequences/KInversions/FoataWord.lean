import KInversions.FoataCycles

namespace KInversions.Foata
open Finset Equiv.Perm
noncomputable section
variable {n : ℕ}

def word (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := (position σ).symm

@[simp] theorem word_position (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    word σ (position σ x)=x := (position σ).symm_apply_apply _

@[simp] theorem position_word (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    position σ (word σ i)=i := (position σ).apply_symm_apply _

theorem first_antitone (σ : Equiv.Perm (Fin n)) {x y : Fin n} (h : position σ x≤position σ y) :
    first σ y≤first σ x := by
  by_contra! lt
  exact h.not_gt ((position_lt σ y x).mpr (Or.inl lt))

theorem first_position_le (σ : Equiv.Perm (Fin n)) (x : Fin n) : position σ (first σ x)≤position σ x := by
  apply le_of_not_gt
  rw [position_lt,first_first,distance_first]
  simp

theorem word_head (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    headOfValue (word σ) x=first σ x := by
  change blockHead (word σ) (position σ x)=first σ x
  apply le_antisymm
  · exact (blockHead_le (π:=word σ) (first_position_le σ x)).trans_eq (word_position _ _)
  · obtain ⟨j,hj,eq⟩ := blockHead_attained (word σ) (position σ x)
    have h : position σ (word σ j)≤position σ x := (position_word _ _).le.trans hj
    exact ((first_antitone σ h).trans (first_le _ _)).trans_eq eq

theorem next_position {σ : Equiv.Perm (Fin n)} (x : Fin n) (nw : σ x≠first σ x) :
    (position σ (σ x)).val=(position σ x).val+1 := by
  have dt := distance_next x nw
  have lt : position σ x<position σ (σ x) :=
    (position_lt σ x (σ x)).mpr (Or.inr ⟨(first_next _ _).symm,by omega⟩)
  by_contra ne
  have lt' : (position σ x).val+1<(position σ (σ x)).val := by
    change (position σ x).val<(position σ (σ x)).val at lt
    omega
  let i : Fin n := ⟨(position σ x).val+1,lt'.trans (position σ (σ x)).isLt⟩
  let y := word σ i
  have a : position σ x < position σ y := by rw [show position σ y=i from position_word _ _]; exact Nat.lt_succ_self _
  have b : position σ y < position σ (σ x) := by rw [show position σ y=i from position_word _ _]; exact lt'
  have s : first σ y=first σ x := le_antisymm (first_antitone σ a.le)
    ((first_next σ x).symm.le.trans (first_antitone σ b.le))
  rw [position_lt,s] at a
  rw [position_lt,s,first_next] at b
  simp only [lt_self_iff_false,false_or,true_and] at a b
  omega

/-- Close each left-minimum block as a cycle. Within a block the successor of
a value is the following letter. The last letter maps to that block's minimum. -/
def closeStep (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  if h : (π.symm x).val+1<n then
    let y := π ⟨(π.symm x).val+1,h⟩
    if headOfValue π y=headOfValue π x then y else headOfValue π x
  else headOfValue π x

theorem close_word (σ : Equiv.Perm (Fin n)) (x : Fin n) : closeStep (word σ) x=σ x := by
  by_cases wrap : σ x=first σ x
  · rw [closeStep]
    split
    · rename_i h
      let j : Fin n := ⟨(position σ x).val+1,h⟩
      let y := word σ j
      have lt : position σ x<position σ y := by rw [show position σ y=j from position_word _ _]; exact Nat.lt_succ_self _
      have diff : headOfValue (word σ) y≠headOfValue (word σ) x := by
        simp only [word_head]
        intro same
        have last := distance_last same wrap
        rw [position_lt,same] at lt
        simp only [lt_self_iff_false,false_or,true_and] at lt
        omega
      change (if headOfValue (word σ) y=headOfValue (word σ) x then y else _) = _
      rw [if_neg diff,word_head,wrap]
    · rw [word_head,wrap]
  · have nx := next_position x wrap
    have valid : (position σ x).val+1<n := nx.symm.trans_lt (position σ (σ x)).isLt
    have eq : (⟨(position σ x).val+1,valid⟩:Fin n)=position σ (σ x) := Fin.ext nx.symm
    change (if h : (position σ x).val+1<n then _ else _) = _
    rw [dif_pos valid]
    dsimp only
    change (if headOfValue (word σ) (word σ ⟨(position σ x).val+1,valid⟩)=headOfValue (word σ) x
      then word σ ⟨(position σ x).val+1,valid⟩ else headOfValue (word σ) x)=σ x
    rw [eq,word_position,word_head,word_head,first_next,if_pos rfl]

theorem word_injective : Function.Injective (word (n:=n)) := by
  intro σ τ eq
  apply Equiv.ext
  intro x
  rw [←close_word σ x,eq,close_word]

/-- In any word, precisely its ascents contribute excedances when closing the
blocks; the link from a block's end back to its head is weakly decreasing. -/
theorem close_rise (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x<closeStep π x ↔ π.symm x∈permAscSet π := by
  rw [permAscSet,mem_ascPositions,closeStep]
  by_cases h : (π.symm x).val+1<n
  · rw [dif_pos h]
    let j : Fin n := ⟨(π.symm x).val+1,h⟩
    have nextI : (∃ l : Fin n, l.val=(π.symm x).val+1 ∧ π (π.symm x)<π l) ↔ x<π j := by
      constructor
      · rintro ⟨l,eq,lt⟩
        have same : l=j := Fin.ext eq
        simpa [same] using lt
      · intro lt; exact ⟨j,rfl,by simpa using lt⟩
    rw [nextI]
    change x<(if headOfValue π (π j)=headOfValue π x then π j else _) ↔ _
    split_ifs with same
    · rfl
    · have diff : blockHead π (π.symm x) ≠ blockHead π j := by
        rw [headOfValue_apply] at same; exact Ne.symm same
      have drop := (adjacent_change (π:=π) (i:=π.symm x) (j:=j) rfl diff).2
      rw [π.apply_symm_apply] at drop
      exact iff_of_false (not_lt_of_ge (headOfValue_le _ _)) (not_lt_of_ge drop.le)
  · rw [dif_neg h]
    refine iff_of_false ((headOfValue_le _ _).not_gt) ?_
    rintro ⟨j,eq,_⟩
    exact h (eq.symm.trans_lt j.isLt)

end
end KInversions.Foata
