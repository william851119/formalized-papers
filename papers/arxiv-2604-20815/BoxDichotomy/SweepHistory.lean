import BoxDichotomy.SweepStep

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n t k T : ℕ} {A : ℕ→Finset (Fin n)} {site : ℕ→Fin n}

structure History (A : ℕ→Finset (Fin n)) (site : ℕ→Fin n) (t k : ℕ) where
  states : ℕ→Finset Tile
  seen : Finset Tile
  valid : ∀ j≤k,∃ S : Snapshot A site t j,S.nodes=states j
  tracked : ∀ j≤k,∀b∈states j,regular A t b → b∈seen
  regularity : ∀ b∈seen,regular A t b
  charge : seen.card*t + 2*(∑ b∈states k,debt site k b) ≤ 2*k

theorem first (ht : 0<t) (hn : 0<n) (zero : A 0=∅) : Nonempty (History A site t 0) := by
  let b : Tile := (0,0,n)
  let S : Snapshot A site t 0 := {
    nodes := {b}
    partition := {
      inside := by simp [b,Tile.lo,Tile.hi,hn]
      covers := by intro v; simp [b,Tile.area,Tile.lo,Tile.hi]
      disj := by simp }
    born := by simp [b,Tile.born]
    short := by simp [b,debt,Tile.born,spent_self,ht]
    size := by simp [b,Tile.born,zero,load]
    alone := by simp }
  refine ⟨⟨fun _=>{b},∅,?_,?_,by simp,?_⟩⟩
  · intro j hj; obtain rfl : j=0 := by omega
    exact ⟨S,rfl⟩
  · intro j _ c hc reg
    obtain rfl : c=b := mem_singleton.mp hc
    simp [regular,b,Tile.born,zero,load] at reg
    omega
  · simp [b,debt,Tile.born,spent_self]

theorem History.extend (H : History A site t k) (ht : 0<t) (endTime : k<T)
    (change : ∀i<T,∀v,v≠site i → (v∈A (i+1) ↔ v∈A i)) : Nonempty (History A site t (k+1)) := by
  obtain ⟨S,rep⟩ := H.valid k le_rfl
  let step := (advance S ht endTime change).some
  let seq (j : ℕ) := if j=k+1 then step.next.nodes else H.states j
  refine ⟨⟨seq,H.seen∪step.new,?_,?_,?_,?_⟩⟩
  · intro j hj
    by_cases eq : j=k+1
    · subst j; exact ⟨step.next,by simp [seq]⟩
    · simpa only [seq,if_neg eq] using H.valid j (by omega)
  · intro j hj b hb reg
    by_cases eq : j=k+1
    · subst j
      have atLast : b∈step.next.nodes := by simpa [seq] using hb
      rcases step.tracked b atLast reg with old|fresh
      · exact mem_union_left _ (H.tracked k le_rfl b (rep ▸ old) reg)
      · exact mem_union_right _ fresh
    · exact mem_union_left _ (H.tracked j (by omega) b (by simpa [seq,eq] using hb) reg)
  · intro b hb
    rcases mem_union.mp hb with h|h
    · exact H.regularity b h
    · exact step.all_reg b h
  · have old := H.charge
    have more := step.charge
    simp only [seq,if_pos rfl]
    change _ + 2*step.next.potential ≤ _
    change _ ≤ 2*(∑ b∈S.nodes,debt site k b)+2 at more
    rw [rep] at more
    have bound := Nat.mul_le_mul_right t (card_union_le H.seen step.new)
    rw [Nat.add_mul] at bound
    omega

theorem history (ht : 0<t) (hn : 0<n) (zero : A 0=∅)
    (change : ∀i<T,∀v,v≠site i → (v∈A (i+1) ↔ v∈A i)) :
    Nonempty (History A site t T) := by
  have all (k : ℕ) (hk : k≤T) : Nonempty (History A site t k) := by
    induction k with
    | zero => exact first ht hn zero
    | succ k ih => exact (ih (by omega)).some.extend ht (by omega) change
  exact all T le_rfl

end
end BoxDichotomy.Sweep
