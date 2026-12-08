import BrownErdosSos.DiamondSeparation

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H F D : Graph V} {t d k : ℕ} {P : Run V}

def RootSparse (D F : Graph V) (d t : ℕ) := ∀ B⊆F,B.Nonempty →
  d*B.card+t≤(vertices B).card ∧ (2≤B.card → (vertices B).card=d*B.card+t → D⊆B)

theorem sparse_root {a b : Finset V} (ne : b≠a) (ha : a.card=d+t) (hb : b.card=d+t)
    (meet : (b∩a).card=t) : RootSparse {b,a} {b,a} d t := by
  intro B sub non
  have card := card_le_card sub
  have pair : ({b,a} : Graph V).card=2 := by simp [ne]
  rw [pair] at card
  by_cases size : 2≤B.card
  · have eq := eq_of_subset_of_card_le sub (by omega)
    subst B
    have count := card_union_add_card_inter b a
    rw [ha,hb,meet] at count
    rw [pair,vertices_insert,vertices_singleton]
    exact ⟨by omega,fun _ _=>Subset.rfl⟩
  · have pos := card_pos.mpr non
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show B.card=1 by omega)
    have xmem := sub (mem_singleton_self x)
    rcases mem_insert.mp xmem with rfl|h
    · simp [hb]
    · obtain rfl := mem_singleton.mp h
      simp [ha]

theorem RootSparse.add (old : RootSparse D F d t) {e : Finset V}
    (ec : e.card=d+t) (meet : (e∩vertices F).card=t)
    (near : ∀x∈F,(e∩x).card<t) : RootSparse D (insert e F) d t := by
  intro B sub non
  by_cases here : e∈B
  · let A := B.erase e
    have af : A⊆F := fun _ h=>mem_of_mem_insert_of_ne (sub (mem_of_mem_erase h)) (ne_of_mem_erase h)
    have eq : insert e A=B := insert_erase here
    have ce : B.card=A.card+1 := by rw [← eq,card_insert_of_notMem (show e∉A by simp [A])]
    rcases A.eq_empty_or_nonempty with zero|pos
    · rw [zero,insert_empty_eq] at eq
      rw [← eq,vertices_singleton,card_singleton,ec,Nat.mul_one]
      exact ⟨le_rfl,by omega⟩
    have ar := old A af pos
    have cv : (vertices B).card=(e∪vertices A).card := by rw [← eq,vertices_insert]
    have count := card_union_add_card_inter e (vertices A)
    have cap := card_le_card (inter_subset_inter_left (s:=e) (vertices_mono af))
    rw [meet] at cap
    rw [← cv,ec] at count
    rw [ce,Nat.mul_succ]
    constructor
    · omega
    intro _ tight
    by_cases two : 2≤A.card
    · exact (ar.2 two (by omega)).trans (erase_subset ..)
    have ap := card_pos.mpr pos
    obtain ⟨x,hx⟩ := card_eq_one.mp (show A.card=1 by omega)
    have xf := af (hx ▸ mem_singleton_self _)
    have lt := near x xf
    have same : (e∩vertices A).card=t := by omega
    rw [hx,vertices_singleton] at same
    omega
  · exact old B (fun _ h=>mem_of_mem_insert_of_ne (sub h) (ne_of_mem_of_not_mem h here)) non

/-- Claim 2.9(1). All subsets attain at least the tree vertex count.
A tight subset of size at least two contains the initial diamond. -/
theorem claim2_9_one (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) : RootSparse P.diamond P.all d t := by
  induction h with
  | root ha hb ne meet =>
    rw [Run.root_all]; exact sparse_root ne (un _ ha) (un _ hb) meet
  | @step B e f old add ih =>
    obtain ⟨q,s,cq,cs,_,eq,ef⟩ := step_meets old add un hk free clean
    obtain ⟨en,fn⟩ := step_no_neighbors old add un hk free clean
    rw [Run.step_all]
    exact (ih.add (un e add.main_mem) (eq ▸ cq.size) en).add (un f add.side_mem) (ef ▸ cs.size) fn

/-- Claim 2.9(2). At sizes at least the main length, all main edges can
be retained, so both terminal missing t-sets are retained as well. -/
theorem claim2_9_two (h : Legal H t P) (un : Uniform H (d+t))
    {a : ℕ} (pos : 0<a) (hi : a≤P.all.card) :
    ∃ B⊆P.all,B.card=a ∧ (vertices B).card≤d*a+t ∧ (P.main.card≤a → P.main⊆B) := by
  by_cases large : P.main.card≤a
  · have dis := h.sizes.2.2
    have full : P.all.card=P.main.card+P.sides.card := card_union_of_disjoint dis
    obtain ⟨U,sub,size⟩ := exists_subset_card_eq (s:=P.sides) (show a-P.main.card≤P.sides.card by omega)
    have cc : (P.main∪U).card=a := by rw [card_union_of_disjoint (dis.mono_right sub),size]; omega
    have inside : P.main∪U⊆P.all := union_subset_union Subset.rfl sub
    exact ⟨_,inside,cc,cc ▸ (h.growth sub).span (un.mono (inside.trans h.inside)),fun _=>subset_union_left⟩
  · obtain ⟨_,B,sub,size,span⟩ := h.all_growth.realizes (un.mono h.inside) pos hi
    exact ⟨B,sub,size,span,fun le=>(large le).elim⟩

end
end BrownErdosSos.EvenUpper
