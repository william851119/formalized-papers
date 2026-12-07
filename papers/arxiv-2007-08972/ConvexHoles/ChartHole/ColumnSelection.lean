import ConvexHoles.ChartHole.ColumnGap

namespace ConvexHoles
open Finset
variable {α : Type*} [LinearOrder α]

/-- A monotone chain whose larger-priority endpoint strictly dominates all
original columns in each open gap, including gaps between nonconsecutive members. -/
structure ColumnChain (S A : Finset α) (rank : α → ℕ) (right : Bool) : Prop where
  subset : A ⊆ S
  ordered : ∀ a ∈ A, ∀ b ∈ A, a < b →
    if right then
      rank a < rank b ∧ ∀ x ∈ S, a < x → x < b → rank x < rank b
    else
      rank b < rank a ∧ ∀ x ∈ S, a < x → x < b → rank x < rank a

theorem ColumnChain.of_interval {S T A : Finset α} {rank : α → ℕ} {right : Bool}
    (chain : ColumnChain T A rank right) (I : ColumnInterval S T) :
    ColumnChain S A rank right := by
  refine ⟨fun x hx => I.subset (chain.subset hx),?_⟩
  intro a ha b hb ab
  have ord := chain.ordered a ha b hb ab
  cases right <;> exact ⟨ord.1,fun x hx ax xb =>
    ord.2 x (I.between (chain.subset ha) (chain.subset hb) hx ax xb) ax xb⟩

private theorem pivot_extend {S T A : Finset α} {rank : α → ℕ} {p : α} {right : Bool}
    (chain : ColumnChain T A rank right) (I : ColumnInterval S T) (hp : p ∈ S)
    (piv : ColumnPivot S T rank p right) :
    p ∉ A ∧ ColumnChain S (insert p A) rank right := by
  have old := chain.of_interval I
  have ps : insert p A ⊆ S := insert_subset hp old.subset
  cases right
  · change ∀ a ∈ T, p < a ∧ ∀ x ∈ S, p < x → x ≤ a → rank x < rank p at piv
    refine ⟨fun h => (piv p (chain.subset h)).1.false,ps,?_⟩
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|ha
    · have bA := (mem_insert.mp hb).resolve_left ab.ne.symm
      have h := (piv b (chain.subset bA)).2
      exact ⟨h b (old.subset bA) ab le_rfl,fun x hx px xb => h x hx px xb.le⟩
    · rcases mem_insert.mp hb with eq|hbo
      · exact (ab.asymm (eq.symm ▸ (piv a (chain.subset ha)).1)).elim
      · exact old.ordered a ha b hbo ab
  · change ∀ a ∈ T, a < p ∧ ∀ x ∈ S, a ≤ x → x < p → rank x < rank p at piv
    refine ⟨fun h => (piv p (chain.subset h)).1.false,ps,?_⟩
    intro a ha b hb ab
    rcases mem_insert.mp hb with rfl|hb
    · have aA := (mem_insert.mp ha).resolve_left ab.ne
      have h := (piv a (chain.subset aA)).2
      exact ⟨h a (old.subset aA) le_rfl ab,fun x hx ax xp => h x hx ax.le xp⟩
    · rcases mem_insert.mp ha with eq|hao
      · exact (ab.asymm (eq.symm ▸ (piv b (chain.subset hb)).1)).elim
      · exact old.ordered a hao b hb ab

/-- A size threshold for the column selection. The sum of the two desired
chain lengths decreases at each recursive choice of an interval. -/
def columnThreshold (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => K + 2^K * columnThreshold K n

theorem columnThreshold_pos (K n : ℕ) : 0 < columnThreshold K n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) ih)

private theorem column_chains (K : ℕ) (rank : α → ℕ) (depth : ℕ) :
    ∀ l r, l+r=depth → ∀ S : Finset α,
    (∀ i, (S.filter (fun x => rank x = i)).card ≤ K) →
    columnThreshold K depth ≤ S.card →
    (∃ A, A.card=l ∧ ColumnChain S A rank false) ∨
      (∃ A, A.card=r ∧ ColumnChain S A rank true) := by
  induction depth with
  | zero =>
    intro l r h S _ _
    have hz : l=0 := by omega
    exact Or.inl ⟨∅,by simp [hz],⟨empty_subset _,by simp⟩⟩
  | succ depth ih =>
    intro l r sizes S cap sz
    cases l with
    | zero => exact Or.inl ⟨∅,rfl,⟨empty_subset _,by simp⟩⟩
    | succ l =>
      cases r with
      | zero => exact Or.inr ⟨∅,rfl,⟨empty_subset _,by simp⟩⟩
      | succ r =>
        obtain ⟨T,p,right,I,ts,hp,piv⟩ :=
          column_gap_exists S rank K _ (columnThreshold_pos K depth) cap sz
        have capT (i : ℕ) : (T.filter (fun x => rank x = i)).card ≤ K :=
          (card_le_card (filter_subset_filter _ I.subset)).trans (cap i)
        cases right
        · obtain ⟨A,hA,c⟩|⟨A,hA,c⟩ := ih l (r+1) (by omega) T capT ts
          · obtain ⟨fresh,next⟩ := pivot_extend c I hp piv
            exact Or.inl ⟨insert p A,by rw [card_insert_of_notMem fresh,hA],next⟩
          · exact Or.inr ⟨A,hA,c.of_interval I⟩
        · obtain ⟨A,hA,c⟩|⟨A,hA,c⟩ := ih (l+1) r (by omega) T capT ts
          · exact Or.inl ⟨A,hA,c.of_interval I⟩
          · obtain ⟨fresh,next⟩ := pivot_extend c I hp piv
            exact Or.inr ⟨insert p A,by rw [card_insert_of_notMem fresh,hA],next⟩

theorem column_chain_exists (S : Finset α) (rank : α → ℕ) (K k : ℕ)
    (cap : ∀ i, (S.filter (fun x => rank x = i)).card ≤ K)
    (sz : columnThreshold K (k+k) ≤ S.card) :
    ∃ right A, A.card=k ∧ ColumnChain S A rank right := by
  obtain ⟨A,hA,c⟩|⟨A,hA,c⟩ := column_chains K rank (k+k) k k rfl S cap sz
  · exact ⟨false,A,hA,c⟩
  · exact ⟨true,A,hA,c⟩

end ConvexHoles
