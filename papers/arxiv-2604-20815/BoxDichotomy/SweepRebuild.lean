import BoxDichotomy.SweepPartition

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n t : ℕ} {U : Finset Tile} {A : Finset (Fin n)} {b : Tile}

structure Retire (U : Finset Tile) (b : Tile) (A : Finset (Fin n)) (t : ℕ) where
  old : Finset Tile
  lo : ℕ
  hi : ℕ
  includes : b∈old
  prior : old⊆U
  range : ∀v : Fin n,v∈interval n lo hi ↔ ∃c∈old,v∈c.area n
  valid : lo<hi ∧ hi≤n
  size : load A lo hi≤8*t
  small : load A lo hi<2*t → old=U

private theorem retire_pair (part : Partition n U) (left right : Tile) (hl : left∈U) (hr : right∈U)
    (touch : left.hi=right.lo) (selected : b=left ∨ b=right)
    (large : 2*t≤load A left.lo left.hi+load A right.lo right.hi)
    (small : load A left.lo left.hi+load A right.lo right.hi≤8*t) :
    Nonempty (Retire U b A t) := by
  obtain ⟨l,ln⟩ := part.inside _ hl
  obtain ⟨r,rn⟩ := part.inside _ hr
  have sum := load_join A (show left.lo≤left.hi by omega) (show left.hi≤right.hi by omega)
  have joined : load A left.lo right.hi=load A left.lo left.hi+load A right.lo right.hi := by
    simpa only [touch] using sum
  refine ⟨⟨{left,right},left.lo,right.hi,by rcases selected with h|h <;> simp [h],
    insert_subset hl (singleton_subset_iff.mpr hr),?_,⟨by omega,rn⟩,by simpa only [joined] using small,?_⟩⟩
  · intro v
    simp [Tile.area,touch]
    omega
  · rw [joined]
    omega

theorem choose_retire (part : Partition n U) (inU : b∈U)
    (cap : ∀c∈U,load A c.lo c.hi≤5*t)
    (positive : U≠{b} → ∀c∈U,t≤load A c.lo c.hi) : Nonempty (Retire U b A t) := by
  by_cases small : load A b.lo b.hi<2*t ∧ U≠{b}
  · obtain ⟨c,hc,ne,touch⟩ := part.neighbor inU small.2
    have bs := positive small.2 b inU
    have cs := positive small.2 c hc
    have cc := cap c hc
    rcases touch with touch|touch
    · exact retire_pair part c b hc inU touch (.inr rfl) (by omega) (by omega)
    · exact retire_pair part b c inU hc touch (.inl rfl) (by omega) (by omega)
  · exact ⟨⟨{b},b.lo,b.hi,by simp,by simpa using inU,by simp [Tile.area],part.inside b inU,
      (cap b inU).trans (by omega),fun h=>by by_contra ne; exact small ⟨h,Ne.symm ne⟩⟩⟩

structure Newborn (n t date lo hi : ℕ) (A : Finset (Fin n)) where
  fresh : Finset Tile
  card_le : fresh.card≤2
  born : ∀c∈fresh,c.born=date
  fit : ∀c∈fresh,c.lo<c.hi ∧ c.hi≤n
  range : ∀v : Fin n,v∈interval n lo hi ↔ ∃c∈fresh,v∈c.area n
  apart : ∀ c∈fresh,∀ d∈fresh,c≠d→Disjoint (c.area n) (d.area n)
  size : ∀c∈fresh,load A c.lo c.hi≤4*t
  small : ∀c∈fresh,load A c.lo c.hi<2*t → fresh={c} ∧ load A lo hi<2*t

private theorem range_pos {i j : ℕ} (h : 0<load A i j) : i<j := by
  obtain ⟨v,hv⟩ := card_pos.mp h
  have b := (in_interval _).mp (mem_inter.mp hv).1
  omega

theorem choose_new (date lo hi : ℕ) (pos : 0<t) (fit : lo<hi ∧ hi≤n)
    (size : load A lo hi≤8*t) : Nonempty (Newborn n t date lo hi A) := by
  by_cases over : 4*t<load A lo hi
  · obtain ⟨cut,lc,ch,lg,lu,rg,ru⟩ := newborn_split A fit.1.le over size
    have left := range_pos (show 0<load A lo cut by omega)
    have right := range_pos (show 0<load A cut hi by omega)
    let x : Tile := (date,lo,cut)
    let y : Tile := (date,cut,hi)
    have order : Disjoint (x.area n) (y.area n) := disjoint_left.mpr (fun u hu hv=>by
      have a := (in_interval _).mp hu
      have b := (in_interval _).mp hv
      change lo≤_ ∧ _<cut at a
      change cut≤_ ∧ _<hi at b
      omega)
    refine ⟨⟨{x,y},by exact card_insert_le .. |>.trans (by simp),?_,?_,?_,?_,?_,?_⟩⟩
    · simp [x,y,Tile.born]
    · simp [x,y,Tile.lo,Tile.hi,left,right,fit.2,ch.trans fit.2]
    · intro v
      simp [x,y,Tile.area,Tile.lo,Tile.hi]
      omega
    · intro a ha b hb ne
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact order | exact order.symm
    · simp [x,y,Tile.lo,Tile.hi,lu,ru]
    · intro c hc small
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl <;> first | exact False.elim (Nat.not_lt_of_ge lg small) | exact False.elim (Nat.not_lt_of_ge rg small)
  · let x : Tile := (date,lo,hi)
    exact ⟨⟨{x},by simp,by simp [x,Tile.born],by simp [x,Tile.lo,Tile.hi,fit],by simp [x,Tile.area,Tile.lo,Tile.hi],
      by simp,by simp [x,Tile.lo,Tile.hi,le_of_not_gt over],by simp [x,Tile.lo,Tile.hi]⟩⟩

end
end BoxDichotomy.Sweep
