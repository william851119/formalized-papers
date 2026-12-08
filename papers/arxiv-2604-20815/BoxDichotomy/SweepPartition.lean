import BoxDichotomy.SweepEvents

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section

abbrev Tile := ℕ × ℕ × ℕ
def Tile.born (b : Tile) := b.1
def Tile.lo (b : Tile) := b.2.1
def Tile.hi (b : Tile) := b.2.2
def Tile.area (b : Tile) (n : ℕ) := interval n b.lo b.hi

structure Partition (n : ℕ) (U : Finset Tile) : Prop where
  inside : ∀ b∈U,b.lo<b.hi ∧ b.hi≤n
  covers : ∀v : Fin n,∃ b∈U,v∈b.area n
  disj : ∀b∈U,∀c∈U,b≠c → Disjoint (b.area n) (c.area n)

variable {n : ℕ} {U : Finset Tile}

theorem Partition.neighbor (part : Partition n U) {b : Tile} (hb : b∈U) (more : U≠{b}) :
    ∃c∈U,c≠b ∧ (c.hi=b.lo ∨ b.hi=c.lo) := by
  obtain ⟨bh,bn⟩ := part.inside b hb
  have overlap {c} (hc : c∈U) (ne : c≠b) {x : Fin n}
      (cb : c.lo≤x.val ∧ x.val<c.hi) (bb : b.lo≤x.val ∧ x.val<b.hi) : False :=
    disjoint_left.mp (part.disj _ hc _ hb ne) ((in_interval _).mpr cb) ((in_interval _).mpr bb)
  by_cases low : 0<b.lo
  · let left : Fin n := ⟨b.lo-1,by omega⟩
    obtain ⟨c,hc,here⟩ := part.covers left
    have loc := (in_interval left).mp here
    change c.lo≤b.lo-1 ∧ b.lo-1<c.hi at loc
    have ne : c≠b := by rintro rfl; omega
    refine ⟨c,hc,ne,Or.inl ?_⟩
    by_contra! no
    have bad := @overlap c hc ne ⟨b.lo,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    exact bad
  · have gap : b.hi<n := by
      by_contra! full
      apply more
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hb,fun c hc=>?_⟩
      by_contra ne
      obtain ⟨ch,cn⟩ := part.inside c hc
      exact @overlap c hc ne ⟨c.lo,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    let next : Fin n := ⟨b.hi,gap⟩
    obtain ⟨c,hc,here⟩ := part.covers next
    have loc := (in_interval next).mp here
    change c.lo≤b.hi ∧ b.hi<c.hi at loc
    have ne : c≠b := by rintro rfl; omega
    refine ⟨c,hc,ne,Or.inr ?_⟩
    by_contra! no
    exact @overlap c hc ne ⟨b.hi-1,by omega⟩ (by dsimp; omega) (by dsimp; omega)

/-- Replace one contiguous run of old blocks by another partition of the
same interval. Every untouched block keeps its original birth time. -/
theorem Partition.replace (part : Partition n U) {old fresh : Finset Tile} {R : Finset (Fin n)}
    (insideOld : old⊆U)
    (oldRegion : ∀v, v∈R ↔ ∃b∈old,v∈b.area n)
    (freshRegion : ∀v, v∈R ↔ ∃b∈fresh,v∈b.area n)
    (bounds : ∀b∈fresh,b.lo<b.hi ∧ b.hi≤n)
    (apart : ∀b∈fresh,∀c∈fresh,b≠c→Disjoint (b.area n) (c.area n)) :
    Partition n ((U\old)∪fresh) := by
  have mixed {b c} (hb : b∈U\old) (hc : c∈fresh) : Disjoint (b.area n) (c.area n) := by
    apply disjoint_left.mpr
    intro v vb vc
    obtain ⟨o,ho,vo⟩ := (oldRegion v).mp ((freshRegion v).mpr ⟨c,hc,vc⟩)
    exact disjoint_left.mp (part.disj b (mem_sdiff.mp hb).1 o (insideOld ho)
      (fun eq=>(mem_sdiff.mp hb).2 (eq ▸ ho))) vb vo
  constructor
  · intro b hb
    rcases mem_union.mp hb with h|h
    · exact part.inside b (mem_sdiff.mp h).1
    · exact bounds b h
  · intro v
    obtain ⟨b,hb,hv⟩ := part.covers v
    by_cases gone : b∈old
    · obtain ⟨c,hc,vc⟩ := (freshRegion v).mp ((oldRegion v).mpr ⟨b,gone,hv⟩)
      exact ⟨c,mem_union_right _ hc,vc⟩
    · exact ⟨b,mem_union_left _ (mem_sdiff.mpr ⟨hb,gone⟩),hv⟩
  · intro b hb c hc ne
    rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hc with hc|hc
    · exact part.disj _ (mem_sdiff.mp hb).1 _ (mem_sdiff.mp hc).1 ne
    · exact mixed hb hc
    · exact (mixed hc hb).symm
    · exact apart b hb c hc ne

end
end BoxDichotomy.Sweep
