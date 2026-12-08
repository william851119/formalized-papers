import KKEntropy.Questions
import Mathlib.Data.Fintype.BigOperators

namespace KKEntropy.Questions.Tripartite
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Vertex (n : ℕ) := Fin 3 × Fin n
abbrev PairIndex (n : ℕ) := Fin 3 × ↥((univ : Finset (Fin n)).powersetCard 2)
abbrev GoodIndex (n : ℕ) := (i : Fin 3) × (↥((univ : Finset (Fin n)).powersetCard 2) ×
  ({j : Fin 3 // j ≠ i} → Fin n))

def pairEdge (p : PairIndex n) : Finset (Vertex n) := p.2.val.image fun x => (p.1,x)
def transversal (f : Fin 3 → Fin n) : Finset (Vertex n) := univ.image fun j => (j,f j)
def four (g : GoodIndex n) : Finset (Vertex n) :=
  pairEdge (g.1,g.2.1) ∪ univ.image (fun j : {j : Fin 3 // j≠g.1} => (j.val,g.2.2 j))

def pairs (n : ℕ) : Finset (Finset (Vertex n)) := univ.image pairEdge
def triples (n : ℕ) : Finset (Finset (Vertex n)) := univ.image transversal

@[simp] theorem mem_pairEdge {p : PairIndex n} {i : Fin 3} {x : Fin n} :
    (i,x)∈pairEdge p ↔ i=p.1 ∧ x∈p.2.val := by simp [pairEdge,eq_comm,and_comm]

@[simp] theorem mem_transversal {f : Fin 3→Fin n} {i x} : (i,x)∈transversal f ↔ x=f i := by
  simp [transversal,eq_comm]

@[simp] theorem mem_four_own (g : GoodIndex n) {x} : (g.1,x)∈four g ↔ x∈g.2.1.val := by
  simp [four]

theorem mem_four_other (g : GoodIndex n) {j x} (ne : j≠g.1) :
    (j,x)∈four g ↔ x=g.2.2 ⟨j,ne⟩ := by
  simp only [four,mem_union,mem_pairEdge,ne,false_and,false_or,mem_image,mem_univ,true_and,Prod.mk.injEq]
  exact ⟨fun ⟨h,eq,eq'⟩ => by subst j; exact eq'.symm,fun eq => ⟨⟨j,ne⟩,rfl,eq.symm⟩⟩

theorem pair_size (p : PairIndex n) : (pairEdge p).card=2 := by
  rw [pairEdge,card_image_of_injective _ (Prod.mk_right_injective p.1)]
  exact mem_powersetCard_univ.mp p.2.property

theorem pair_injective : Function.Injective (pairEdge (n:=n)) := by
  intro p q eq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<p.2.val.card by rw [mem_powersetCard_univ.mp p.2.property]; decide)
  have mem : (p.1,x)∈pairEdge q := eq ▸ mem_pairEdge.mpr ⟨rfl,hx⟩
  obtain ⟨i,P⟩ := p; obtain ⟨j,Q⟩ := q
  obtain rfl : i=j := (mem_pairEdge.mp mem).1
  congr 1; apply Subtype.ext; ext y
  have h := congrArg (fun E : Finset (Vertex n) => (i,y)∈E) eq
  simpa using h

theorem transversal_injective : Function.Injective (transversal (n:=n)) := by
  intro f g eq
  exact funext fun i => mem_transversal.mp (eq ▸ (mem_transversal.mpr rfl : (i,f i)∈transversal f))

theorem transversal_size (f : Fin 3→Fin n) : (transversal f).card=3 := by
  rw [transversal,card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]
  simp

theorem four_injective : Function.Injective (four (n:=n)) := by
  intro g h eq
  have same : g.1=h.1 := by
    by_contra ne
    have sub : g.2.1.val ⊆ {h.2.2 ⟨g.1,ne⟩} := by
      intro x hx
      apply mem_singleton.mpr
      exact (mem_four_other h ne).mp (eq ▸ (mem_four_own g).mpr hx)
    have small := card_le_card sub
    rw [mem_powersetCard_univ.mp g.2.1.property,card_singleton] at small
    omega
  obtain ⟨i,⟨P,f⟩⟩ := g; obtain ⟨j,⟨Q,h⟩⟩ := h
  obtain rfl : i=j := same
  have ep : P=Q := by
    apply Subtype.ext; ext x
    have mem := congrArg (fun U : Finset (Vertex n) => (i,x)∈U) eq
    change ((i,x)∈four ⟨i,(P,f)⟩)=((i,x)∈four ⟨i,(Q,h)⟩) at mem
    exact (mem_four_own (⟨i,⟨P,f⟩⟩ : GoodIndex n)).symm.trans
      ((iff_of_eq mem).trans (mem_four_own (⟨i,⟨Q,h⟩⟩ : GoodIndex n)))
  have ef : f=h := by
    funext j
    have ne : j.val≠i := j.property
    exact (mem_four_other (⟨i,⟨Q,h⟩⟩ : GoodIndex n) ne).mp
      (eq ▸ (mem_four_other (⟨i,⟨P,f⟩⟩ : GoodIndex n) ne).mpr rfl)
  subst Q; subst h; rfl

theorem pair_count (n : ℕ) : (pairs n).card=3*n.choose 2 := by
  rw [pairs,card_image_of_injective _ pair_injective]; simp [PairIndex,Fintype.card_prod]

theorem triple_count (n : ℕ) : (triples n).card=n^3 := by
  rw [triples,card_image_of_injective _ transversal_injective]; simp

theorem index_count (n : ℕ) : Fintype.card (GoodIndex n)=3*n.choose 2*n^2 := by
  have sc (i : Fin 3) : Fintype.card {j : Fin 3 // j≠i}=2 := by
    rw [Fintype.card_subtype_compl (fun j => j=i)]
    simp
  simp [GoodIndex,Fintype.card_sigma,Fintype.card_prod,sc,Nat.mul_assoc]

end
end KKEntropy.Questions.Tripartite
