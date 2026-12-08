import BrownErdosSos.Components
import BrownErdosSos.RamseyColor

namespace BrownErdosSos.Ramsey
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {r k : ℕ} {H G : Graph V}

structure Split (e : Finset V) (r : ℕ) where
  part : Bool→Finset V
  size : ∀b,(part b).card=r
  cover : part false∪part true=e
  distinct : Function.Injective part

theorem Split.subset {e : Finset V} (s : Split e r) (b : Bool) : s.part b⊆e := by
  apply Subset.trans (s₂:=s.part false∪s.part true) _ (subset_of_eq s.cover)
  cases b
  · exact subset_union_left
  · exact subset_union_right

/-- Put a different fresh vertex in each half. -/
theorem fresh_split (e U : Finset V) (hr : 2≤r) (size : e.card=2*r) (new : 2≤(e\U).card) :
    ∃s : Split e r,∀b,¬s.part b⊆U := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp new
  obtain ⟨ae,au⟩ := mem_sdiff.mp ha
  obtain ⟨be,bu⟩ := mem_sdiff.mp hb
  have av : {a}⊆e.erase b := singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,ae⟩)
  obtain ⟨A,parent,sub,ac⟩ := exists_subsuperset_card_eq av (by simp; omega : ({a}:Finset V).card≤r)
    (by rw [card_erase_of_mem be,size]; omega)
  have se := sub.trans (erase_subset ..)
  have aA := singleton_subset_iff.mp parent
  have bB : b∈e\A := mem_sdiff.mpr ⟨be,fun h=>(mem_erase.mp (sub h)).1 rfl⟩
  let half : Bool→Finset V := fun i=>if i then e\A else A
  have neq : A≠e\A := fun eq=>(mem_sdiff.mp (eq ▸ aA)).2 aA
  refine ⟨⟨half,?_,?_,?_⟩,?_⟩
  · intro i
    cases i <;> simp [half,ac,card_sdiff_of_subset se,size]
    omega
  · simpa [half,union_comm] using sdiff_union_of_subset se
  · intro i j eq
    cases i <;> cases j <;> simp_all [half]
  · intro i inc
    cases i
    · exact au (inc aA)
    · exact bu (inc bB)

structure Splits (H : Graph V) (r : ℕ) where
  split : (e : ↥H)→Split e.val r
  unique : ∀e f : ↥H,∀i j,(split e).part i=(split f).part j → e=f ∧ i=j

theorem strict_clean (un : Uniform H (r+r)) (h : StrictFree H r r k) : Clean H r r k := by
  intro B sub block
  obtain ⟨pos,lt,small,_⟩ := block
  by_cases many : 2≤B.card
  · have lo := h.2 B.card many lt B sub rfl
    omega
  · obtain ⟨e,eq⟩ := card_eq_one.mp (by omega : B.card=1)
    subst B
    simp only [vertices_singleton,card_singleton,Nat.mul_one] at small
    exact small.not_ge (un e (sub (mem_singleton_self e))).ge

theorem connected_splits (hr : 2≤r) (hk : 0<k) (un : Uniform H (r+r))
    (h : StrictFree H r r k) (conn : TConnected r G) (inc : G⊆H) : Nonempty (Splits G r) := by
  classical
  induction conn with
  | one e =>
    have size : e.card=2*r := by rw [un e (inc (mem_singleton_self e))]; omega
    obtain ⟨s,_⟩ := fresh_split e ∅ hr size (by simpa using (show 2≤e.card by omega))
    let he (x : ↥({e} : Graph V)) : x.val=e := mem_singleton.mp x.property
    let S (x : ↥({e} : Graph V)) : Split x.val r := (he x).symm ▸ s
    refine ⟨⟨S,fun x y i j eq=>?_⟩⟩
    have xy : x=y := Subtype.ext ((he x).trans (he y).symm)
    subst y
    exact ⟨rfl,(S x).distinct eq⟩
  | @attach B e prev conn hp fresh touch ih =>
    have old : B⊆H := (subset_insert ..).trans inc
    have n := conn.tight old un hk h.1 (strict_clean un h)
    have n' := (conn.attach hp fresh touch).tight inc un hk h.1 (strict_clean un h)
    have larger := n'.2
    rw [vertices_insert,card_insert_of_notMem fresh,Nat.mul_succ] at larger
    have diff := card_sdiff_add_card e (vertices B)
    have new : 2≤(e\vertices B).card := by omega
    have ec : e.card=2*r := by rw [un e (inc (mem_insert_self ..))]; omega
    obtain ⟨s,out⟩ := fresh_split e (vertices B) hr ec new
    obtain ⟨Q⟩ := ih old
    let S (x : ↥(insert e B)) : Split x.val r :=
      if hx : x.val=e then hx.symm ▸ s else Q.split ⟨x.val,mem_of_mem_insert_of_ne x.property hx⟩
    have away (x : ↥B) (i j : Bool) : s.part i≠(Q.split x).part j := by
      intro eq
      exact out i (eq ▸ ((Q.split x).subset j).trans (edge_subset_vertices x.property))
    refine ⟨⟨S,?_⟩⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩ i j eq
    by_cases xeq : x=e <;> by_cases yeq : y=e
    · subst x; subst y
      exact ⟨rfl,s.distinct (by simpa [S] using eq)⟩
    · subst x
      exact (away ⟨y,mem_of_mem_insert_of_ne hy yeq⟩ i j (by simpa [S,yeq] using eq)).elim
    · subst y
      exact (away ⟨x,mem_of_mem_insert_of_ne hx xeq⟩ j i (by simpa [S,xeq] using eq.symm)).elim
    · obtain ⟨a,b⟩ := Q.unique ⟨x,mem_of_mem_insert_of_ne hx xeq⟩
          ⟨y,mem_of_mem_insert_of_ne hy yeq⟩ i j (by simpa [S,xeq,yeq] using eq)
      exact ⟨Subtype.ext (congrArg (fun z : ↥B=>z.val) a),b⟩

theorem distinct_splits (hr : 2≤r) (hk : 0<k) (un : Uniform H (r+r))
    (h : StrictFree H r r k) : Nonempty (Splits H r) := by
  classical
  let C := (exists_components H r).some
  have member (e : ↥H) : ∃ B∈C.parts,e.val∈B := by
    have he : e.val∈C.parts.biUnion id := (subset_of_eq C.cover.symm) e.property
    exact mem_biUnion.mp he
  let part (e : ↥H) := (member e).choose
  have pm (e : ↥H) : part e∈C.parts ∧ e.val∈part e := (member e).choose_spec
  let Q (B : Graph V) (b : B∈C.parts) := (connected_splits hr hk un h (C.connected B b) (C.subset b)).some
  let S (e : ↥H) := (Q (part e) (pm e).1).split ⟨e.val,(pm e).2⟩
  have inShadow (e : ↥H) (i) : (S e).part i∈shadow (part e) r :=
    mem_biUnion.mpr ⟨e.val,(pm e).2,mem_powersetCard.mpr ⟨(S e).subset i,(S e).size i⟩⟩
  refine ⟨⟨S,?_⟩⟩
  intro e f i j eq
  by_cases same : part e=part f
  · have move (x : ↥H) (B) (hb : part x=B) :
        (Q B (hb ▸ (pm x).1)).split ⟨x.val,hb ▸ (pm x).2⟩=S x := by subst B; rfl
    have inj := (Q (part f) (pm f).1).unique ⟨e.val,same ▸ (pm e).2⟩ ⟨f.val,(pm f).2⟩ i j
    obtain ⟨u,v⟩ := inj (by rw [move e _ same]; exact eq)
    exact ⟨Subtype.ext (congrArg (fun z : ↥(part f)=>z.val) u),v⟩
  · exact (disjoint_left.mp (C.shadow_apart (pm e).1 (pm f).1 same) (inShadow e i) (eq ▸ inShadow f j)).elim

end
end BrownErdosSos.Ramsey
