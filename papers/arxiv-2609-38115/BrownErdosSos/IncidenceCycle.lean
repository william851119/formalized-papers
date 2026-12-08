import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring

namespace BrownErdosSos
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I X : Type*}

/-- A cyclic sequence of distinct rows and distinct marks in an incidence relation. -/
structure IncidenceCycle (R : I→X→Prop) (z : ℕ) [NeZero z] where
  row : Fin z ↪ I
  mark : Fin z ↪ X
  incoming : ∀i,R (row i) (mark i)
  outgoing : ∀i,R (row i) (mark (i+1))

variable {R : I→X→Prop} {z : ℕ} [NeZero z]

def IncidenceCycle.rotate (C : IncidenceCycle R z) (a : Fin z) : IncidenceCycle R z where
  row := (Equiv.addLeft a).toEmbedding.trans C.row
  mark := (Equiv.addLeft a).toEmbedding.trans C.mark
  incoming i := C.incoming (a+i)
  outgoing i := by simpa [add_assoc] using C.outgoing (a+i)

def IncidenceCycle.reverse (C : IncidenceCycle R z) : IncidenceCycle R z where
  row := (Equiv.neg (Fin z)).toEmbedding.trans C.row
  mark := ((Equiv.neg (Fin z)).trans (Equiv.addRight 1)).toEmbedding.trans C.mark
  incoming i := C.outgoing (-i)
  outgoing i := by simpa [neg_add_rev] using C.incoming (-i)

def incidenceAdj (R : I→X→Prop) : I⊕X → I⊕X → Prop
  | .inl i,.inr x | .inr x,.inl i => R i x
  | _,_ => False

def incidenceGraph (R : I→X→Prop) : SimpleGraph (I⊕X) where
  Adj := incidenceAdj R
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a=>by cases a <;> exact id⟩

private theorem side_change {a b : I⊕X} (h : (incidenceGraph R).Adj a b) :
    b.isRight ↔ ¬a.isRight := by
  cases a <;> cases b <;> simp_all [incidenceGraph,incidenceAdj]

private theorem right_at {x : X} (w : (incidenceGraph R).Walk (.inr x) (.inr x))
    (i : ℕ) (hi : i≤w.length) : (w.getVert i).isRight ↔ Even i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [side_change (w.adj_getVert_succ (show i<w.length by omega)),ih (by omega),Nat.even_add_one]

private theorem root_cycle {x : X} (w : (incidenceGraph R).Walk (.inr x) (.inr x))
    (cy : w.IsCycle) : ∃ z : ℕ,∃ h : 2≤z,
      letI : NeZero z := ⟨by omega⟩
      Nonempty (IncidenceCycle R z) := by
  have even := (right_at w w.length le_rfl).mp (by simp)
  obtain ⟨z,lz⟩ := even
  have pos := cy.three_le_length
  have hz : 2≤z := by omega
  letI : NeZero z := ⟨by omega⟩
  have right (i : Fin z) : ∃a : X,w.getVert (2*i.val)=.inr a := by
    have side := (right_at w (2*i.val) (by omega)).mpr ⟨i.val,by omega⟩
    cases he : w.getVert (2*i.val) with
    | inl a => simp [he] at side
    | inr a => exact ⟨a,rfl⟩
  have left (i : Fin z) : ∃a : I,w.getVert (2*i.val+1)=.inl a := by
    have side := (right_at w (2*i.val+1) (by omega)).not.mpr (by rintro ⟨a,eq⟩; omega)
    cases he : w.getVert (2*i.val+1) with
    | inl a => exact ⟨a,rfl⟩
    | inr a => simp [he] at side
  choose cols hc using right
  choose rows hr using left
  refine ⟨z,hz,⟨⟨⟨rows,?_⟩,⟨cols,?_⟩,?_,?_⟩⟩⟩
  · intro i j eq
    have ij := cy.getVert_injOn' (x₁:=2*i.val+1) (x₂:=2*j.val+1)
      (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) (by rw [hr i,hr j,eq])
    exact Fin.ext (by omega)
  · intro i j eq
    have ij := cy.getVert_injOn' (x₁:=2*i.val) (x₂:=2*j.val)
      (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) (by rw [hc i,hc j,eq])
    exact Fin.ext (by omega)
  · intro i
    have h := w.adj_getVert_succ (i:=2*i.val) (by omega)
    rw [hc,hr] at h
    exact h
  · intro i
    have h := w.adj_getVert_succ (i:=2*i.val+1) (by omega)
    rw [hr] at h
    have next : w.getVert (2*i.val+1+1)=.inr (cols (i+1)) := by
      by_cases last : i.val+1=z
      · have eq : i+1=0 := Fin.ext (by
          change (i.val+1%z)%z=0
          rw [Nat.mod_eq_of_lt (show 1<z by omega),last,Nat.mod_self])
        rw [eq,show 2*i.val+1+1=w.length by omega,Walk.getVert_length]
        simpa using hc 0
      · have eq : (i+1).val=i.val+1 := Fin.val_add_one_of_lt' (by omega)
        rw [← hc (i+1),eq]
        congr 1
    rw [next] at h
    exact h

theorem exists_incidenceCycle_of_not_acyclic (bad : ¬(incidenceGraph R).IsAcyclic) :
    ∃ z : ℕ,∃ h : 2≤z,letI : NeZero z := ⟨by omega⟩; Nonempty (IncidenceCycle R z) := by
  unfold SimpleGraph.IsAcyclic at bad
  push Not at bad
  obtain ⟨a,w,cy⟩ := bad
  cases a with
  | inr x => exact root_cycle w cy
  | inl i =>
    have pos := cy.three_le_length
    have adj := w.adj_getVert_succ (i:=0) (by omega)
    rw [Walk.getVert_zero] at adj
    cases he : w.getVert 1 with
    | inl j => rw [he] at adj; exact False.elim adj
    | inr x =>
      have mem : Sum.inr x∈w.support := he ▸ w.getVert_mem_support 1
      exact root_cycle (w.rotate _ mem) ((w.isCycle_rotate mem).mpr cy)

end
end BrownErdosSos
