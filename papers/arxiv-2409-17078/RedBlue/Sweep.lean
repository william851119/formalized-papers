import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.Push

namespace RedBlue
open Finset

namespace Sweep

open scoped Classical
noncomputable section

variable {α : Type*} [LinearOrder α]

/-- Points of a closed sector, indexed in the angular order of a half-plane.
The pivot is omitted from the ordered sets and counted once in each sector. -/
def slice (S : Finset α) (e : α × α) : Finset α :=
  S.filter fun x => e.1 ≤ x ∧ x ≤ e.2

@[simp] theorem mem_slice {S : Finset α} {e : α × α} {x : α} :
    x ∈ slice S e ↔ x ∈ S ∧ e.1 ≤ x ∧ x ≤ e.2 := by simp [slice]

structure Good (R B : Finset α) (e : α × α) : Prop where
  left_mem : e.1 ∈ R
  right_mem : e.2 ∈ B
  lt : e.1 < e.2
  count : (slice B e).card = ((slice R e).card + 3) / 3

/-- Each good sector contains two successive rays of different colors. -/
theorem Good.adjacent {R B : Finset α} {e : α × α} (g : Good R B e) (dis : Disjoint R B) :
    ∃ r ∈ slice R e, ∃ b ∈ slice B e, r < b ∧
      ∀ x ∈ R ∪ B, ¬ (r < x ∧ x < b) := by
  let U := slice B e
  have une : U.Nonempty := ⟨e.2, mem_slice.mpr ⟨g.right_mem,g.lt.le,le_rfl⟩⟩
  let b := U.min' une
  have bm : b ∈ U := min'_mem ..
  obtain ⟨bB,ab,bc⟩ := mem_slice.mp bm
  have ab' : e.1 < b := lt_of_le_of_ne ab (fun h => Finset.disjoint_left.mp dis g.left_mem (h ▸ bB))
  let V := R.filter fun x => e.1 ≤ x ∧ x < b
  have vne : V.Nonempty := ⟨e.1,mem_filter.mpr ⟨g.left_mem,le_rfl,ab'⟩⟩
  let r := V.max' vne
  have rm : r ∈ V := max'_mem ..
  obtain ⟨rR,ar,rb⟩ := mem_filter.mp rm
  refine ⟨r,mem_slice.mpr ⟨rR,ar,rb.le.trans bc⟩,b,bm,rb,?_⟩
  intro x hx ⟨rx,xb⟩
  rcases mem_union.mp hx with h|h
  · exact rx.not_ge (le_max' V x (mem_filter.mpr ⟨h,ar.trans rx.le,xb⟩))
  · exact xb.not_ge (min'_le U x (mem_slice.mpr ⟨h,ar.trans rx.le,xb.le.trans bc⟩))

private def eligible (R B : Finset α) (a : α) : Finset α :=
  B.filter fun b => a ≤ b ∧ (slice R (a,b)).card+1 ≤ 3*(slice B (a,b)).card

private theorem first_good (R B : Finset α) (dis : Disjoint R B) {a : α} (ar : a ∈ R)
    (hit : (eligible R B a).Nonempty) :
    Good R B (a,(eligible R B a).min' hit) := by
  let b := (eligible R B a).min' hit
  have mem : b ∈ eligible R B a := min'_mem ..
  obtain ⟨bB,ab,low⟩ := mem_filter.mp mem
  have strict : a<b := lt_of_le_of_ne ab (fun eq => Finset.disjoint_left.mp dis ar (eq ▸ bB))
  refine ⟨ar,bB,strict,?_⟩
  let U := (slice B (a,b)).erase b
  have add : U.card+1 = (slice B (a,b)).card :=
    card_erase_add_one (mem_slice.mpr ⟨bB,ab,le_rfl⟩)
  suffices hi : 3*U.card < (slice R (a,b)).card+1 by
    change (slice B (a,b)).card = ((slice R (a,b)).card+3)/3
    omega
  by_cases ne : U.Nonempty
  · let c := U.max' ne
    have cm : c ∈ U := max'_mem ..
    obtain ⟨cb,hc⟩ := mem_erase.mp cm
    obtain ⟨cB,ac,cle⟩ := mem_slice.mp hc
    have clt : c<b := lt_of_le_of_ne cle cb
    have hs : U ⊆ slice B (a,c) := by
      intro q hq
      obtain ⟨qB,aq,_⟩ := mem_slice.mp (mem_erase.mp hq).2
      exact mem_slice.mpr ⟨qB,aq,le_max' U q hq⟩
    have hr : slice R (a,c) ⊆ slice R (a,b) := by
      intro q hq
      obtain ⟨qR,aq,qc⟩ := mem_slice.mp hq
      exact mem_slice.mpr ⟨qR,aq,qc.trans cle⟩
    by_contra! high
    have earlier : c ∈ eligible R B a :=
      mem_filter.mpr ⟨cB,ac,by have := card_le_card hs; have := card_le_card hr; omega⟩
    exact clt.not_ge (min'_le _ _ earlier)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private theorem past_last (R B : Finset α) (a : α) (end_ : ¬ (eligible R B a).Nonempty) :
    3*(B.filter (a ≤ ·)).card < (R.filter (a ≤ ·)).card+1 := by
  let T := B.filter (a ≤ ·)
  by_cases ne : T.Nonempty
  · let b := T.max' ne
    obtain ⟨bB,ab⟩ := mem_filter.mp (show b ∈ T from max'_mem ..)
    have eq : T = slice B (a,b) := by
      ext x
      exact ⟨fun h => mem_slice.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,le_max' T x h⟩,
        fun h => mem_filter.mpr ⟨(mem_slice.mp h).1,(mem_slice.mp h).2.1⟩⟩
    have sub : slice R (a,b) ⊆ R.filter (a ≤ ·) := fun x h =>
      mem_filter.mpr ⟨(mem_slice.mp h).1,(mem_slice.mp h).2.1⟩
    change 3*T.card < _
    rw [eq]
    by_contra! large
    exact end_ ⟨b,mem_filter.mpr ⟨bB,ab,(Nat.add_le_add_right (card_le_card sub) 1).trans large⟩⟩
  · change 3*T.card < _
    simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private def tailPoints (S : Finset α) (T : Set α) : Finset α := S.filter (· ∈ T)

private structure Scan (R B : Finset α) where
  blocks : Finset (α × α)
  good : ∀ e ∈ blocks, Good R B e
  apart : ∀ e ∈ blocks, ∀ f ∈ blocks, e ≠ f → e.2 < f.1 ∨ f.2 < e.1
  tail : Set α
  upper : IsUpperSet tail
  bad : 3*(tailPoints B tail).card < (tailPoints R tail).card+1
  reds : (∑ e ∈ blocks, (slice R e).card) + (tailPoints R tail).card = R.card

private theorem trim_slice (S : Finset α) {e : α × α} {b : α} (h : b < e.1) :
    slice (S.filter (b < ·)) e = slice S e := by
  ext x
  simp only [mem_slice,mem_filter]
  exact ⟨fun ⟨⟨hs,_⟩,bounds⟩ => ⟨hs,bounds⟩,
    fun ⟨hs,hx,hy⟩ => ⟨⟨hs,h.trans_le hx⟩,hx,hy⟩⟩

private theorem scan_exists (R B : Finset α) (dis : Disjoint R B) : Nonempty (Scan R B) := by
  classical
  by_cases hn : R.Nonempty
  · let a := R.min' hn
    have ar : a ∈ R := min'_mem ..
    have least (x) (hx : x∈R) : a≤x := min'_le R x hx
    by_cases hit : (eligible R B a).Nonempty
    · let b := (eligible R B a).min' hit
      let e : α × α := (a,b)
      have ok : Good R B e := first_good R B dis ar hit
      let R' := R.filter (b < ·)
      let B' := B.filter (b < ·)
      have decrease : R'.card<R.card := by
        apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩)
        intro eq
        have mem : a ∈ R' := by change a∈R.filter (b < ·); rwa [eq]
        exact ok.lt.asymm (mem_filter.mp mem).2
      obtain ⟨next⟩ := scan_exists R' B' (dis.mono (filter_subset ..) (filter_subset ..))
      have later (f) (hf : f∈next.blocks) : b<f.1 := (mem_filter.mp (next.good f hf).left_mem).2
      have fresh : e ∉ next.blocks := fun he => ok.lt.asymm (later e he)
      let T := next.tail ∩ Set.Ioi b
      have tail_eq (S : Finset α) :
          tailPoints S T = tailPoints (S.filter (b < ·)) next.tail := by
        ext x
        simp [tailPoints,T,and_comm,and_left_comm]
      refine ⟨⟨insert e next.blocks,?_,?_,T,next.upper.inter (isUpperSet_Ioi b),?_,?_⟩⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · exact ok
        · have g := next.good f hf
          refine ⟨(mem_filter.mp g.left_mem).1,(mem_filter.mp g.right_mem).1,g.lt,?_⟩
          simpa only [R',B',trim_slice _ (later f hf)] using g.count
      · intro f hf g hg ne
        rcases mem_insert.mp hf with rfl|hf
        · rcases mem_insert.mp hg with rfl|hg
          · exact (ne rfl).elim
          · exact Or.inl (later g hg)
        · rcases mem_insert.mp hg with rfl|hg
          · exact Or.inr (later f hf)
          · exact next.apart _ hf _ hg ne
      · simpa only [tail_eq] using next.bad
      · rw [sum_insert fresh,tail_eq]
        have sums : (∑ f ∈ next.blocks, (slice R f).card) =
            ∑ f ∈ next.blocks, (slice R' f).card := by
          apply sum_congr rfl
          intro f hf
          rw [show slice R' f = slice R f from trim_slice R (later f hf)]
        have split : (slice R e).card + R'.card = R.card := by
          have eq : slice R e = R.filter (· ≤ b) := by
            ext x
            simp only [mem_slice,mem_filter]
            exact ⟨fun ⟨hr,_,hx⟩ => ⟨hr,hx⟩,fun ⟨hr,hx⟩ => ⟨hr,least _ hr,hx⟩⟩
          rw [eq]
          simpa only [R',not_le] using card_filter_add_card_filter_not (s:=R) (fun x => x ≤ b)
        rw [sums,Nat.add_assoc,next.reds,split]
    · have ici (S : Finset α) : tailPoints S (Set.Ici a) = S.filter (a ≤ ·) := by
        ext x
        simp [tailPoints]
      have tailR : tailPoints R (Set.Ici a) = R := by
        rw [ici]
        ext x
        exact ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h,least _ h⟩⟩
      refine ⟨⟨∅,by simp,by simp,Set.Ici a,isUpperSet_Ici _,?_,?_⟩⟩
      · simpa only [ici] using past_last R B a hit
      · simp [tailR]
  · refine ⟨⟨∅,by simp,by simp,∅,isUpperSet_empty,?_,?_⟩⟩
    · simp [tailPoints]
    · simp [tailPoints,not_nonempty_iff_eq_empty.mp hn]
termination_by R.card

/-- The good sectors from one scan direction cover at least half the red
points other than the pivot. -/
structure Cover (R B : Finset α) where
  blocks : Finset (α × α)
  good : ∀ e ∈ blocks, Good R B e
  apart : ∀ e ∈ blocks, ∀ f ∈ blocks, e ≠ f → e.2 < f.1 ∨ f.2 < e.1
  covers : R.card ≤ 2*∑ e ∈ blocks, (slice R e).card

/-- Reflecting the sweep exchanges the two ends of the ordered half-plane.
If its two unsuccessful tails meet, they would cover all the blue points,
contradicting the color balance. -/
theorem balanced_sweep (R B : Finset α) (dis : Disjoint R B)
    (two : 2≤R.card) (balance : R.card≤B.card) :
    Nonempty (Cover R B) ∨ Nonempty (Cover (α := αᵒᵈ) R B) := by
  classical
  obtain ⟨l⟩ := scan_exists R B dis
  obtain ⟨r⟩ := scan_exists (α:=αᵒᵈ) R B dis
  let RT : Finset α := tailPoints (α:=αᵒᵈ) R r.tail
  let BT : Finset α := tailPoints (α:=αᵒᵈ) B r.tail
  have separate : Disjoint l.tail (r.tail : Set α) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    have unionB : B ⊆ tailPoints B l.tail ∪ BT := by
      intro b h
      rcases le_total a b with le|le
      · exact mem_union_left _ (mem_filter.mpr ⟨h,l.upper le ha⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,r.upper le hb⟩)
    have count : B.card ≤ (tailPoints B l.tail).card + BT.card := (card_le_card unionB).trans (card_union_le _ _)
    have lcap := card_le_card (show tailPoints R l.tail ⊆ R from filter_subset ..)
    have rcap : RT.card ≤ R.card := card_le_card (filter_subset ..)
    have lb := l.bad
    have rb : 3*BT.card < RT.card+1 := r.bad
    omega
  have fd : Disjoint (tailPoints R l.tail) RT :=
    Finset.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp separate (mem_filter.mp hx).2
       (mem_filter.mp hy).2
  have joined : tailPoints R l.tail ∪ RT ⊆ R :=
    union_subset (filter_subset ..) (filter_subset ..)
  have ct : (tailPoints R l.tail ∪ RT).card ≤ R.card := card_le_card joined
  rw [card_union_of_disjoint fd] at ct
  by_cases h : R.card ≤ 2*∑ e ∈ l.blocks, (slice R e).card
  · exact Or.inl ⟨⟨l.blocks,l.good,l.apart,h⟩⟩
  · refine Or.inr ⟨⟨r.blocks,r.good,r.apart,?_⟩⟩
    have hl := l.reds
    have hr : (∑ e ∈ r.blocks, (slice (α:=αᵒᵈ) R e).card) +
      RT.card = R.card := r.reds
    change R.card ≤ 2*∑ e ∈ r.blocks, (slice (α:=αᵒᵈ) R e).card
    omega

end
end Sweep
end RedBlue
