import BrownErdosSos.Dangerous
import BrownErdosSos.PackingCopies
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q : ℕ}

/-- In the balanced blow-up, a transversal chooses one label in each of the old vertex classes. -/
abbrev Transversal (V : Type*) (N : ℕ) := V→Fin N

def embed (f : Transversal V N) : V↪V×Fin N :=
  ⟨fun v=>(v,f v),fun _ _ eq=>congrArg Prod.fst eq⟩

def imageVertices (F : Fin q→Transversal V N) : Finset (V×Fin N) :=
  univ.biUnion fun i=>univ.map (embed (F i))

theorem mem_imageVertices (F : Fin q→Transversal V N) (v : V) (z : Fin N) :
    (v,z)∈imageVertices F ↔ ∃i,F i v=z := by
  simp [imageVertices,embed]

def vertexOverlap (F : Fin q→Transversal V N) := q*Fintype.card V-(imageVertices F).card

/-- A dangerous set together with the chosen vertex in each of its classes
identifies an auxiliary edge and its complete label in the junction multihypergraph. -/
abbrev Mark (B : Graph V) (N : ℕ) := (p : B) × (↥p.val→Fin N)

def restriction (p : Finset V) (f : Transversal V N) : p→Fin N := fun v=>f v.val

def imagesAt (F : Fin q→Transversal V N) (p : Finset V) :=
  univ.image fun i=>restriction p (F i)

def usedMarks (B : Graph V) (F : Fin q→Transversal V N) : Finset (Mark B N) :=
  univ.sigma fun p=>imagesAt F p.val

def junctionScope {B : Graph V} (F : Fin q→Transversal V N) (mark : Mark B N) :=
  univ.filter fun i=>restriction mark.1.val (F i)=mark.2

/-- Definition 3.10. Equal scopes with distinct labels give distinct junctions. -/
def junctions (B : Graph V) (F : Fin q→Transversal V N) : Finset (Mark B N) :=
  (usedMarks B F).filter fun mark=>2≤(junctionScope F mark).card

/-- The second overlap in Definition 3.14 counts repeated restrictions for each dangerous set. -/
def dangerousOverlap (B : Graph V) (F : Fin q→Transversal V N) :=
  ∑p : B,(q-(imagesAt F p.val).card)

omit [Fintype V] in
theorem imagesAt_card_le (F : Fin q→Transversal V N) (p : Finset V) : (imagesAt F p).card≤q :=
  card_image_le.trans_eq (by simp)

omit [Fintype V] in
theorem usedMarks_add_overlap (B : Graph V) (F : Fin q→Transversal V N) :
    (usedMarks B F).card+dangerousOverlap B F=q*B.card := by
  simp only [usedMarks,card_sigma,dangerousOverlap,←sum_add_distrib]
  have each (p : B) : (imagesAt F p.val).card+(q-(imagesAt F p.val).card)=q := by
    have le := imagesAt_card_le F p.val
    omega
  simp [each,Nat.mul_comm]

theorem mark_card {r t b : ℕ} (S : Seed V r t) :
    Fintype.card (Mark (dangerous S b) N)=(dangerous S b).card*N^t := by
  rw [Fintype.card_sigma]
  have each (p : dangerous S b) : Fintype.card (↥p.val→Fin N)=N^t := by
    simp [(mem_dangerous S b p.val).mp p.prop |>.1]
  simp [each]

end
end BrownErdosSos.Alteration
