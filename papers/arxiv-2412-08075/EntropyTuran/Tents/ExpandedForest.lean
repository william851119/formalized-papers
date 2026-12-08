import EntropyTuran.Tents.CutSeparation

namespace EntropyTuran.Tents.Expanded
open Finset Function
open scoped Classical
noncomputable section
variable {c d N : ℕ}

def initial (d c : ℕ) : Finset (Fin c) := univ.filter (fun v=>v.val<d)

@[simp] theorem mem_initial {v : Fin c} : v∈initial d c ↔ v.val<d := by simp [initial]

theorem card_initial (le : d≤c) : (initial d c).card=d := by
  let f : Fin d ↪ Fin c := Fin.castLEEmb le
  have eq : initial d c=univ.map f := by
    ext v
    constructor
    · intro h; exact mem_map.mpr ⟨⟨v,(mem_initial.mp h)⟩,mem_univ _,Fin.ext rfl⟩
    · rintro h; obtain ⟨x,_,rfl⟩ := mem_map.mp h
      exact mem_initial.mpr x.isLt
  simp [eq]

/-- The distinguished wing uses the whole core. Earlier numbered wings
use the short core together with the distinguished wing. -/
def bag (d : ℕ) (t : Fin N) : CutVertex c N→Finset (CutVertex c N)
  | .inlₗ v => cutSet (Iic v) ∅
  | .inrₗ m => cutSet (if OrderDual.ofDual m=t then univ else initial d c)
      (if OrderDual.ofDual m<t then {OrderDual.ofDual m,t} else {OrderDual.ofDual m})

@[simp] theorem cc (t : Fin N) (u v : Fin c) : core u∈bag d t (core v) ↔ u≤v := by
  change core u∈cutSet (Iic v) (∅ : Finset (Fin N)) ↔ _
  simp
@[simp] theorem wc (t : Fin N) (u : Fin N) (v : Fin c) : wing u∉bag d t (core v) := by
  change wing u∉cutSet (Iic v) (∅ : Finset (Fin N))
  simp
@[simp] theorem cw (t : Fin N) (u : Fin c) (m : Fin N) :
    core u∈bag d t (wing m) ↔ m=t ∨ u.val<d := by
  unfold bag wing
  change core u∈cutSet (if m=t then univ else initial d c) _↔_
  by_cases eq : m=t <;> simp [eq]
@[simp] theorem ww (t : Fin N) (u m : Fin N) :
    wing u∈bag d t (wing m : CutVertex c N) ↔ u=m ∨ u=t ∧ m<t := by
  change wing u∈cutSet (if m=t then univ else initial d c) (if m<t then {m,t} else {m}) ↔ _
  by_cases lt : m<t <;> simp [lt]

theorem card_core (t : Fin N) (v : Fin c) : (bag d t (core v)).card=v.val+1 := by
  change (cutSet (Iic v) (∅ : Finset (Fin N))).card=_
  simp [cutSet_card,Fin.card_Iic]

theorem card_wing (le : d≤c) (t m : Fin N) : (bag d t (wing m : CutVertex c N)).card=
    if m=t then c+1 else if m<t then d+2 else d+1 := by
  change (cutSet (if m=t then univ else initial d c) (if m<t then {m,t} else {m})).card=_
  by_cases eq : m=t
  · simp [eq,cutSet_card]
  · by_cases lt : m<t <;> simp [eq,lt,cutSet_card,card_initial le]

private theorem self (t : Fin N) (u : CutVertex c N) : u∈bag d t u := by
  cases u with
  | inl a => exact (cc t a a).mpr le_rfl
  | inr a => exact (ww t _ _).mpr (Or.inl rfl)

private theorem ends (t : Fin N) (v w : CutVertex c N) (h : w∈bag d t v) : w≤v := by
  cases v with
  | inl b =>
    cases w with
    | inl a => exact Sum.Lex.inl_le_inl_iff.mpr ((cc t a b).mp h)
    | inr a => exact (wc t _ _ h).elim
  | inr b =>
    cases w with
    | inl a => exact Sum.Lex.inl_le_inr _ _
    | inr a =>
      apply Sum.Lex.inr_le_inr_iff.mpr
      rcases (ww t _ _).mp h with eq|⟨eq,lt⟩
      · exact eq.symm.le
      · exact lt.le.trans_eq eq.symm

private theorem nest (t : Fin N) (v w u : CutVertex c N)
    (hu : u∈bag d t v) (hw : w∈bag d t v) (ord : u≤w) : u∈bag d t w := by
  cases w with
  | inl b =>
    cases u with
    | inl a => exact (cc t a b).mpr (Sum.Lex.inl_le_inl_iff.mp ord)
    | inr a => exact (Sum.Lex.not_inr_le_inl ord).elim
  | inr b =>
    cases v with
    | inl a => exact (wc t _ _ hw).elim
    | inr m =>
      have wb := (ww t _ _).mp hw
      cases u with
      | inl a =>
        have ua := (cw t _ _).mp hu
        apply (cw t _ _).mpr
        grind
      | inr a =>
        have ua := (ww t _ _).mp hu
        have ab : OrderDual.ofDual b≤OrderDual.ofDual a :=
          (Sum.Lex.inr_le_inr_iff (α:=Fin c) (β:=(Fin N)ᵒᵈ)).mp ord
        apply (ww t _ _).mpr
        rcases ua with ax|⟨at',lt⟩ <;> rcases wb with bx|⟨bt,lt'⟩
        · exact Or.inl (ax.trans bx.symm)
        · exact (lt'.not_ge (bt ▸ ax ▸ ab)).elim
        · exact Or.inr ⟨at',bx ▸ lt⟩
        · exact Or.inl (at'.trans bt.symm)

def forest {k : ℕ} (le : d≤c) (big : c+1≤k) (short : d+2≤k) (t : Fin N) :
    Forest (CutVertex c N) k where
  face E := E=∅ ∨ ∃ v,E⊆bag d t v
  downward := by rintro E F sub (rfl|⟨v,inc⟩); exact Or.inl (subset_empty.mp sub); exact Or.inr ⟨v,sub.trans inc⟩
  empty_face := Or.inl rfl
  size := by
    rintro E (rfl|⟨v,inc⟩)
    · simp
    · apply (card_le_card inc).trans
      cases v with
      | inl a =>
        change (bag d t (core a)).card≤_
        rw [card_core]; omega
      | inr a =>
        change (bag d t (wing (OrderDual.ofDual a) : CutVertex c N)).card≤_
        rw [card_wing le]
        split_ifs <;> omega
  bag := bag d t
  bag_face v := Or.inr ⟨v,Subset.rfl⟩
  mem_bag := self t
  ends := ends t
  largest := by
    rintro E v (rfl|⟨a,inc⟩) hv last
    · exact (notMem_empty _ hv).elim
    · exact fun u hu=>nest t a v u (inc hu) (inc hv) (last u hu)

end
end EntropyTuran.Tents.Expanded
