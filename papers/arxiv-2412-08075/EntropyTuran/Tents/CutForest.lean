import EntropyTuran.Tents.Sampling
import Mathlib.Data.Sum.Order
import Mathlib.Data.Finset.Sum

namespace EntropyTuran.Tents
open Finset Function
open scoped Classical
noncomputable section

/-- The order in the second proof of Theorem 7.1 is forward on the core
vertices and reversed on the numbered vertices `w`. -/
abbrev CutVertex (c N : ℕ) := Fin c ⊕ₗ (Fin N)ᵒᵈ

def core {c N : ℕ} (v : Fin c) : CutVertex c N := Sum.inlₗ v
def wing {c N : ℕ} (m : Fin N) : CutVertex c N := Sum.inrₗ (OrderDual.toDual m)

def cutBag {c N : ℕ} (T : Finset (Fin N)) : CutVertex c N → Finset (CutVertex c N)
  | .inlₗ v => (Iic v).disjSum ∅
  | .inrₗ m => univ.disjSum (insert (OrderDual.ofDual m) (T.filter fun j => OrderDual.ofDual m < j))

@[simp] theorem core_in_core {c N : ℕ} (T : Finset (Fin N)) (u v : Fin c) :
    core u ∈ cutBag T (core v : CutVertex c N) ↔ u ≤ v := by
  exact inl_mem_disjSum.trans mem_Iic

@[simp] theorem wing_not_core {c N : ℕ} (T : Finset (Fin N)) (u : Fin N) (v : Fin c) :
    wing u ∉ cutBag T (core v : CutVertex c N) := by
  exact fun h => notMem_empty _ (inr_mem_disjSum.mp h)

@[simp] theorem core_in_wing {c N : ℕ} (T : Finset (Fin N)) (u : Fin c) (m : Fin N) :
    core u ∈ cutBag T (wing m : CutVertex c N) := inl_mem_disjSum.mpr (mem_univ _)

@[simp] theorem wing_in_wing {c N : ℕ} (T : Finset (Fin N)) (u m : Fin N) :
    wing u ∈ cutBag T (wing m : CutVertex c N) ↔ u = m ∨ u ∈ T ∧ m < u := by
  exact inr_mem_disjSum.trans (mem_insert.trans (or_congr_right mem_filter))

private theorem cutBag_self {c N : ℕ} (T : Finset (Fin N)) (u : CutVertex c N) : u ∈ cutBag T u := by
  cases u with
  | inl x => exact (core_in_core T x x).mpr le_rfl
  | inr x => exact (wing_in_wing T _ _).mpr (Or.inl rfl)

private theorem cutBag_ends {c N : ℕ} (T : Finset (Fin N)) (v w : CutVertex c N)
    (h : w ∈ cutBag T v) : w ≤ v := by
  cases v with
  | inl a =>
    cases w with
    | inl b => exact Sum.Lex.inl_le_inl_iff.mpr ((core_in_core T b a).mp h)
    | inr b => exact (wing_not_core T _ _ h).elim
  | inr a =>
    cases w with
    | inl b => exact Sum.Lex.inl_le_inr _ _
    | inr b =>
      rcases (wing_in_wing T _ _).mp h with eq | ⟨_,lt⟩
      · cases eq; rfl
      · exact Sum.Lex.inr_le_inr_iff.mpr lt.le

private theorem cutBag_intersection {c N : ℕ} (T : Finset (Fin N))
    (v w u : CutVertex c N) (hu : u ∈ cutBag T v) (hw : w ∈ cutBag T v) (le : u ≤ w) :
    u ∈ cutBag T w := by
  cases w with
  | inl b =>
    cases u with
    | inl a => exact (core_in_core T a b).mpr (Sum.Lex.inl_le_inl_iff.mp le)
    | inr a => exact (Sum.Lex.not_inr_le_inl le).elim
  | inr b =>
    cases u with
    | inl a => exact core_in_wing T a _
    | inr a =>
      cases v with
      | inl x => exact (wing_not_core T _ _ hu).elim
      | inr x =>
        have ua := (wing_in_wing T _ _).mp hu
        have wb := (wing_in_wing T _ _).mp hw
        have order : a ≤ b := (Sum.Lex.inr_le_inr_iff (α:=Fin c) (β:=(Fin N)ᵒᵈ)).mp le
        have ab : OrderDual.ofDual b ≤ OrderDual.ofDual a := order
        apply (wing_in_wing T _ _).mpr
        rcases ab.eq_or_lt with eq | lt
        · exact Or.inl eq.symm
        · refine Or.inr ⟨?_,lt⟩
          rcases ua with ax | ⟨mem,_⟩
          · rcases wb with bx | ⟨_,xb⟩
            · exact (lt.ne (bx.trans ax.symm)).elim
            · exact ((ax ▸ lt).asymm xb).elim
          · exact mem

theorem cutBag_card_core {c N : ℕ} (T : Finset (Fin N)) (v : Fin c) :
    (cutBag T (core v : CutVertex c N)).card = v.val+1 := by
  change ((Iic v).disjSum (∅ : Finset (Fin N))).card = _
  simp [Fin.card_Iic]

theorem cutBag_card_wing {c N : ℕ} (T : Finset (Fin N)) (m : Fin N) :
    (cutBag T (wing m : CutVertex c N)).card = c+(T.filter (m < ·)).card+1 := by
  change ((univ : Finset (Fin c)).disjSum (insert m (T.filter (m < ·)))).card = _
  simp [card_insert_of_notMem,Nat.add_assoc]

/-- The cutoff forests of (7.1) and Theorem 8.1. The set of cutoff positions
contains the starting position (index zero in this formalization). -/
def cutForest {c N i : ℕ} (T : Finset (Fin N)) (first : ∃m∈T, m.val = 0)
    (count : T.card = i+1) : Forest (CutVertex c N) (c+i+1) where
  face E := E = ∅ ∨ ∃v, E ⊆ cutBag T v
  downward := by rintro E F sub (rfl | ⟨v,m⟩); exact Or.inl (subset_empty.mp sub); exact Or.inr ⟨v,sub.trans m⟩
  empty_face := Or.inl rfl
  size := by
    rintro E (rfl | ⟨v,sub⟩)
    · simp
    · apply (card_le_card sub).trans
      cases v with
      | inl a =>
        change (cutBag T (core a : CutVertex c N)).card ≤ _
        rw [cutBag_card_core T a]
        omega
      | inr a =>
        change (cutBag T (wing (OrderDual.ofDual a) : CutVertex c N)).card ≤ _
        rw [cutBag_card_wing T (OrderDual.ofDual a)]
        obtain ⟨z,hz,h0⟩ := first
        have less : (T.filter (OrderDual.ofDual a < ·)).card < T.card := by
          apply card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
          intro eq
          have lt := (mem_filter.mp (eq.symm ▸ hz)).2
          have hlt : (OrderDual.ofDual a).val < z.val := lt
          omega
        omega
  bag := cutBag T
  bag_face v := Or.inr ⟨v,Subset.rfl⟩
  mem_bag := cutBag_self T
  ends := cutBag_ends T
  largest := by
    rintro E v (rfl | ⟨t,sub⟩) hv last
    · exact (notMem_empty _ hv).elim
    · exact fun u hu => cutBag_intersection T t v u (sub hu) (sub hv) (last u hu)

end
end EntropyTuran.Tents
