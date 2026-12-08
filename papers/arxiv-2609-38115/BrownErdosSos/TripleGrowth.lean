import BrownErdosSos.Seeds
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def missing (S : Seed V 3 2) := (univ : Finset V).powersetCard 2\S.J
abbrev Pair (S : Seed V 3 2) := ↥(missing S)
abbrev Next (S : Seed V 3 2) := V ⊕ (Pair S × Bool)
variable (S : Seed V 3 2)

def liftSet (e : Finset V) : Finset (Next S) := e.map .inl
def fresh (p : Pair S) : Finset (Next S) := {.inr (p,false),.inr (p,true)}
def block (p : Pair S) := liftSet S p.val∪fresh S p
def wing (p : Pair S) (u : V) := insert (.inl u) (fresh S p)
def diamond (p : Pair S) := p.val.image (wing S p)
def lifted (A : Graph V) := A.image (liftSet S)
def nextEdges := lifted S S.E∪univ.biUnion (diamond S)
def nextPairs := lifted S S.J∪univ.biUnion (fun p=>(block S p).powersetCard 2)

theorem pair_card (p : Pair S) : p.val.card=2 := (mem_powersetCard.mp (mem_sdiff.mp p.property).1).2
theorem pair_out (p : Pair S) : p.val∉S.J := (mem_sdiff.mp p.property).2
theorem lift_injective : Function.Injective (liftSet S) := Finset.map_injective _
@[simp] theorem inl_lift (u : V) (e : Finset V) : Sum.inl u∈liftSet S e ↔ u∈e := by simp [liftSet]
@[simp] theorem inr_lift (x : Pair S × Bool) (e : Finset V) : Sum.inr x∉liftSet S e := by simp [liftSet]
@[simp] theorem inl_fresh (u : V) (p : Pair S) : Sum.inl u∉fresh S p := by simp [fresh]
@[simp] theorem inr_fresh (q p : Pair S) (b : Bool) : Sum.inr (q,b)∈fresh S p ↔ q=p := by
  cases b <;> simp [fresh]
@[simp] theorem inl_wing (u v : V) (p : Pair S) : Sum.inl u∈wing S p v ↔ u=v := by simp [wing]
@[simp] theorem inr_wing (q p : Pair S) (b : Bool) (u : V) : Sum.inr (q,b)∈wing S p u ↔ q=p := by simp [wing]
@[simp] theorem inl_block (u : V) (p : Pair S) : Sum.inl u∈block S p ↔ u∈p.val := by simp [block]
@[simp] theorem inr_block (q p : Pair S) (b : Bool) : Sum.inr (q,b)∈block S p ↔ q=p := by simp [block]
@[simp] theorem card_fresh (p : Pair S) : (fresh S p).card=2 := by simp [fresh]
@[simp] theorem card_lift (e : Finset V) : (liftSet S e).card=e.card := by simp [liftSet]
@[simp] theorem card_wing (p : Pair S) (u : V) : (wing S p u).card=3 := by simp [wing]
theorem lift_fresh_disjoint (e : Finset V) (p : Pair S) : Disjoint (liftSet S e) (fresh S p) := by
  apply disjoint_left.mpr
  rintro (u|⟨q,i⟩) <;> simp
theorem card_block (p : Pair S) : (block S p).card=4 := by
  rw [block,card_union_of_disjoint (lift_fresh_disjoint ..),card_lift,pair_card,card_fresh]

theorem wing_injective {p q : Pair S} {u v : V} (eq : wing S p u=wing S q v) : p=q ∧ u=v := by
  constructor
  · apply (inr_wing S p q false v).mp
    rw [← eq]; simp
  · apply (inl_wing S u v q).mp
    rw [← eq]; simp

theorem wing_ne_lift (p : Pair S) (u : V) (e : Finset V) : wing S p u≠liftSet S e := by
  intro eq
  have yes : Sum.inr (p,false)∈wing S p u := by simp
  exact inr_lift S _ _ (eq ▸ yes)

theorem wing_sub (p : Pair S) {v : V} (hv : v∈p.val) : wing S p v⊆block S p := by
  apply insert_subset ((inl_block S v p).mpr hv) subset_union_right

theorem diamond_card (p : Pair S) : (diamond S p).card=2 := by
  rw [diamond,card_image_of_injective _ (fun _ _ eq=>(wing_injective S eq).2),pair_card]

theorem diamond_disjoint {p q : Pair S} (ne : p≠q) : Disjoint (diamond S p) (diamond S q) := by
  apply disjoint_left.mpr
  intro e ep eq
  obtain ⟨u,_,hu⟩ := mem_image.mp ep
  obtain ⟨v,_,hv⟩ := mem_image.mp eq
  exact ne (wing_injective S (hu.trans hv.symm)).1

theorem old_of_block {p : Pair S} {e : Finset V} (inside : liftSet S e⊆block S p) : e⊆p.val :=
  fun u h=>(inl_block S u p).mp (inside ((inl_lift S u e).mpr h))

theorem common_blocks {p q : Pair S} (ne : p≠q) {z : Finset (Next S)} (hp : z⊆block S p)
    (hq : z⊆block S q) : z⊆liftSet S p.val := by
  rintro (v|⟨a,i⟩) hv
  · exact (inl_lift S _ _).mpr ((inl_block S _ _).mp (hp hv))
  · exact (ne (((inr_block S _ _ _).mp (hp hv)).symm.trans ((inr_block S _ _ _).mp (hq hv)))).elim

theorem block_pairs_disjoint {p q : Pair S} (ne : p≠q) :
    Disjoint ((block S p).powersetCard 2) ((block S q).powersetCard 2) := by
  apply disjoint_left.mpr
  intro z hp hq
  obtain ⟨zp,zc⟩ := mem_powersetCard.mp hp
  obtain ⟨zq,_⟩ := mem_powersetCard.mp hq
  have e := eq_of_subset_of_card_le (common_blocks S ne zp zq) (by simp [pair_card,zc])
  have f := eq_of_subset_of_card_le (common_blocks S ne.symm zq zp) (by simp [pair_card,zc])
  exact ne (Subtype.ext (lift_injective S (e.symm.trans f)))

theorem old_new_edges : Disjoint (lifted S S.E) (univ.biUnion (diamond S)) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  obtain ⟨p,_,y⟩ := mem_biUnion.mp h
  obtain ⟨u,_,eq⟩ := mem_image.mp y
  exact wing_ne_lift S p u e eq

theorem old_new_pairs : Disjoint (lifted S S.J) (univ.biUnion fun p=>(block S p).powersetCard 2) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨p,_,y⟩ := mem_biUnion.mp h
  have sub := old_of_block S (mem_powersetCard.mp y).1
  have eq := eq_of_subset_of_card_le sub (by rw [pair_card,S.uniformJ e he])
  exact pair_out S p (eq ▸ he)

theorem next_edge_card : (nextEdges S).card=S.E.card+2*(missing S).card := by
  rw [nextEdges,card_union_of_disjoint (old_new_edges S),lifted,card_image_of_injective _ (lift_injective S),
    card_biUnion (fun _ _ _ _ ne=>diamond_disjoint S ne)]
  simp [diamond_card,Nat.mul_comm]

theorem next_pair_card : (nextPairs S).card=S.J.card+6*(missing S).card := by
  rw [nextPairs,card_union_of_disjoint (old_new_pairs S),lifted,card_image_of_injective _ (lift_injective S),
    card_biUnion (fun _ _ _ _ ne=>block_pairs_disjoint S ne)]
  simp [card_powersetCard,card_block,Nat.mul_comm,Nat.choose]

theorem all_old_pairs {e : Finset V} (ec : e.card=2) : liftSet S e∈nextPairs S := by
  by_cases old : e∈S.J
  · exact mem_union_left _ (mem_image_of_mem _ old)
  · let p : Pair S := ⟨e,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,old⟩⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_univ _,mem_powersetCard.mpr
      ⟨(subset_union_left : liftSet S p.val⊆block S p),by simp [ec]⟩⟩)

end
end BrownErdosSos.Triple
