import BoxDichotomy.ConstraintPlan

namespace BoxDichotomy.Constraints
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {V : P→Type*} [∀i,Fintype (V i)]

/-- Along a list of constraints either a small part or a complete pair ends the search,
or both endpoint sizes shrink at each visit. The number of tiles bounds the loss in
edge count at every step. -/
theorem tile_path (B : Family P V) {b K : ℕ} (hb : 2≤b)
    (lim : Cover.countBound (Fintype.card P) b≤K) (kp : 0<K) (L : List (P×P))
    (valid : ∀e∈L,e.1≠e.2) (S : Domains V) (pos : 0<(tuples B S).card) :
    ∃ T : Domains V, (∀i,T i⊆S i) ∧ (tuples B S).card≤K^L.length*(tuples B T).card ∧
      ((∃i,sizes T i<b) ∨ (∃e∈L,e∉constraints B T) ∨ ∀i,sizes T i*b^(visits L i)≤sizes S i) := by
  induction L generalizing S with
  | nil => exact ⟨S,fun _=>Subset.rfl,by simp,Or.inr (Or.inr (fun _=>by simp [visits]))⟩
  | cons e L ih =>
    obtain ⟨a,c⟩ := e
    have ne : a≠c := valid (a,c) (by simp)
    have one : 1≤K^(L.length+1) := Nat.one_le_pow _ _ kp
    by_cases small : ∃i,sizes S i<b
    · exact ⟨S,fun _=>Subset.rfl,Nat.le_mul_of_pos_left _ one,Or.inl small⟩
    push Not at small
    obtain ⟨C,count⟩ := Cover.box_cover (fun x : S a=>B a x.val) (fun y : S c=>B c y.val)
      (by omega : 0<b) (by simpa [sizes] using small a) (by simpa [sizes] using small c)
    obtain ⟨piece,mem,large⟩ := heavy_tile S ne C (count.trans lim) pos
    let U := narrow S piece
    have subU : ∀i,U i⊆S i := narrow_sub S ne piece
    have gain : (tuples B S).card≤K*(tuples B U).card := large
    rcases C.good piece mem with whole|partial'
    · have ke : K≤K^(L.length+1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos kp _)
      exact ⟨U,subU,gain.trans (Nat.mul_le_mul_right _ ke),
        Or.inr (Or.inl ⟨(a,c),by simp,narrow_complete S ne piece whole⟩)⟩
    · have posU : 0<(tuples B U).card := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at gain; omega
      obtain ⟨T,subT,gainT,result⟩ := ih (fun e h=>valid e (by simp [h])) U posU
      have bound := gain.trans (Nat.mul_le_mul_left K gainT)
      refine ⟨T,fun i=>(subT i).trans (subU i),by
        simpa only [List.length_cons,pow_succ',Nat.mul_assoc] using bound,?_⟩
      rcases result with sm|⟨e,he,miss⟩|reduced
      · exact Or.inl sm
      · exact Or.inr (Or.inl ⟨e,by simp [he],miss⟩)
      · right; right
        have sz := narrow_size S ne piece
        have left : sizes U a*b≤sizes S a := by
          change sizes (narrow S piece) a*b≤_; rw [sz.1]
          exact (Nat.le_div_iff_mul_le (by omega : 0<b)).mp (by simpa [sizes] using partial'.1)
        have right' : sizes U c*b≤sizes S c := by
          change sizes (narrow S piece) c*b≤_; rw [sz.2]
          exact (Nat.le_div_iff_mul_le (by omega : 0<b)).mp (by simpa [sizes] using partial'.2)
        intro i
        have localSize : sizes U i*b^(touches (a,c) i)≤sizes S i := by
          by_cases l : i=a
          · subst i; simpa [touches] using left
          by_cases r : i=c
          · subst i; simpa [touches] using right'
          simpa [touches,l,r,sizes] using card_le_card (subU i)
        change sizes T i*b^(touches (a,c) i+visits L i)≤sizes S i
        rw [Nat.add_comm,pow_add,←Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (reduced i)).trans localSize

end
end BoxDichotomy.Constraints
