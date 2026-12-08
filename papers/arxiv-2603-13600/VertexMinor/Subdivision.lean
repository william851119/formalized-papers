import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Tauto

namespace VertexMinor
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V]

/-- Use the increasing orientation to index an unordered pair of distinct roots. -/
def rootPairs (S : Finset V) := (S ×ˢ S).filter fun e => e.1<e.2

@[simp] theorem mem_rootPairs {S : Finset V} {e : V×V} :
    e∈rootPairs S ↔ e.1∈S ∧ e.2∈S ∧ e.1<e.2 := by simp [rootPairs,and_assoc]

theorem roots_and_internal (S : Finset V) : S.card + 2*(rootPairs S).card=S.card^2 := by
  let rev := (rootPairs S).map (Equiv.prodComm V V).toEmbedding
  have memRev (x y : V) : (x,y)∈rev ↔ x∈S ∧ y∈S ∧ y<x := by
    change _∈(rootPairs S).map _ ↔ _
    rw [mem_map_equiv]
    simp [and_left_comm]
  have both : rootPairs S∪rev=S.offDiag := by
    ext ⟨x,y⟩
    rw [mem_union,mem_rootPairs,memRev,mem_offDiag]
    simp only
    constructor
    · rintro (⟨a,b,h⟩|⟨a,b,h⟩)
      exact ⟨a,b,h.ne⟩
      exact ⟨a,b,h.ne'⟩
    · rintro ⟨a,b,h⟩
      rcases lt_or_gt_of_ne h with l|r <;> tauto
  have dis : Disjoint (rootPairs S) rev := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h h'
    exact (mem_rootPairs.mp h).2.2.asymm (memRev x y |>.mp h').2.2
  have h := congrArg card both
  rw [card_union_of_disjoint dis,offDiag_card] at h
  simp only [rev,card_map] at h
  have sqle : S.card≤S.card*S.card := Nat.le_mul_self _
  rw [pow_two]
  omega

/-- The two fresh internal vertices attach to the prescribed endpoints and no other old vertex. -/
structure ExtendsPath (G : SimpleGraph V) (F : Finset V) (e : V×V) (a b : V) : Prop where
  first_fresh : a∉F
  second_fresh : b∉F
  link : G.Adj a b
  first_neighbors : ∀x∈F, G.Adj a x ↔ x=e.1
  second_neighbors : ∀x∈F, G.Adj b x ↔ x=e.2

/-- The ordered assembly of an induced subdivision. Each root pair is processed once. -/
inductive Subdivided (G : SimpleGraph V) (S : Finset V) : Finset (V×V) → Finset V → Prop
  | nil : Subdivided G S ∅ ∅
  | add {E R e a b} (old : Subdivided G S E R) (pair : e∈rootPairs S) (fresh : e∉E)
      (path : ExtendsPath G (S∪R) e a b) :
      Subdivided G S (insert e E) (insert a (insert b R))

/-- Definition A.1. The root edges are unrestricted. Extra vertices in R, if present, are isolated
inside S ∪ R. The selected vertices are the two internal vertices of each specified path. -/
def CleanSubdivision (G : SimpleGraph V) (S R : Finset V) : Prop :=
  Disjoint S R ∧ ∃ core ⊆ R, Subdivided G S (rootPairs S) core ∧
    ∀ z∈R, z∉core → ∀ x∈S∪R, ¬G.Adj z x

def Good (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (S F : Finset V), S.card=k → S⊆F → F.card≤k^2 →
    ∀ e∈rootPairs S, ∃ a b, ExtendsPath G F e a b

namespace Subdivided
variable {G : SimpleGraph V} {S R : Finset V} {E : Finset (V×V)}

theorem disjoint (h : Subdivided G S E R) : Disjoint S R := by
  induction h with
  | nil => simp
  | add old pair fresh path ih =>
    rw [disjoint_insert_right,disjoint_insert_right]
    exact ⟨fun a => path.first_fresh (mem_union_left _ a),fun b => path.second_fresh (mem_union_left _ b),ih⟩

theorem size (h : Subdivided G S E R) : R.card=2*E.card := by
  induction h with
  | nil => simp
  | add old pair fresh path ih =>
    rw [card_insert_of_notMem (fun ha=> (mem_insert.mp ha).elim path.link.ne (fun a => path.first_fresh (mem_union_right _ a))),
      card_insert_of_notMem (fun b => path.second_fresh (mem_union_right _ b)),card_insert_of_notMem fresh,ih]
    omega
end Subdivided

/-- Lemma A.4. At each stage the forbidden set contains every root and all previous internal vertices. -/
theorem lemmaA_4 {G : SimpleGraph V} {k : ℕ} (good : Good G k) (S : Finset V) (count : S.card=k) :
    ∃ R, CleanSubdivision G S R ∧ (S∪R).card=k^2 := by
  have build (E : Finset (V×V)) (sub : E⊆rootPairs S) : ∃R, Subdivided G S E R := by
    induction E using Finset.induction_on with
    | empty => exact ⟨∅,.nil⟩
    | insert e E fresh ih =>
      obtain ⟨R,old⟩ := ih (fun x hx=>sub (mem_insert_of_mem hx))
      have small : (S∪R).card≤k^2 := by
        rw [card_union_of_disjoint old.disjoint,old.size,←count,←roots_and_internal]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card (fun x hx=>sub (mem_insert_of_mem hx)))) _
      have ep := sub (mem_insert_self ..)
      obtain ⟨a,b,path⟩ := good S (S∪R) count subset_union_left small e ep
      exact ⟨_,.add old ep fresh path⟩
  obtain ⟨R,h⟩ := build _ Subset.rfl
  refine ⟨R,⟨h.disjoint,R,Subset.rfl,h,fun z hz absent => (absent hz).elim⟩,?_⟩
  rw [card_union_of_disjoint h.disjoint,h.size,roots_and_internal,count]

end
end VertexMinor
