import EdgeInducibility.EdgeSelections
import EdgeInducibility.Extrema
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding

namespace EdgeInducibility.TwoParts
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {L R L' R' : Type*}

/-- Complete cross edges, an independent right side, and optionally a complete left side. -/
def graph (c : Bool) (L R : Type*) : SimpleGraph (L ⊕ R) where
  Adj a b := match a,b with
    | .inl x,.inl y => c=true ∧ x≠y
    | .inr _,.inr _ => False
    | _,_ => True
  symm := ⟨by rintro (a|a) (b|b) h <;> simp_all [ne_comm]⟩
  loopless := ⟨fun a => by cases a <;> simp⟩

theorem graph_false : graph false L R=completeBipartiteGraph L R := by
  ext x y; cases x <;> cases y <;> simp [graph,completeBipartiteGraph]

def embedding (c : Bool) (l : L ↪ L') (r : R ↪ R') :
    graph c L R ↪g graph c L' R' where
  toEmbedding := Function.Embedding.sumMap l r
  map_rel_iff' := by rintro (a|a) (b|b) <;> simp [graph,l.injective.eq_iff]

def iso (c : Bool) (l : L ≃ L') (r : R ≃ R') : graph c L R ≃g graph c L' R' where
  toEquiv := l.sumCongr r
  map_rel_iff' := by rintro (a|a) (b|b) <;> simp [graph]

def flip : graph false L R ≃g graph false R L where
  toEquiv := Equiv.sumComm ..
  map_rel_iff' := by rintro (a|a) (b|b) <;> simp [graph]

variable [Fintype L] [Fintype R]

theorem degree_left (c : Bool) (x : L) :
    (graph c L R).degree (.inl x)=(if c then Fintype.card L-1 else 0)+Fintype.card R := by
  cases c with
  | false =>
    have eq : (graph false L R).neighborFinset (.inl x)=(∅ : Finset L).disjSum (univ : Finset R) := by
      ext (a|a) <;> simp [graph]
    rw [←card_neighborFinset_eq_degree,eq]; simp
  | true =>
    have eq : (graph true L R).neighborFinset (.inl x)=((univ : Finset L).erase x).disjSum (univ : Finset R) := by
      ext (a|a) <;> simp [graph,ne_comm]
    rw [←card_neighborFinset_eq_degree,eq]; simp

theorem degree_right (c : Bool) (x : R) : (graph c L R).degree (.inr x)=Fintype.card L := by
  have eq : (graph c L R).neighborFinset (.inr x)=(univ : Finset L).disjSum (∅ : Finset R) := by
    ext (a|a) <;> simp [graph]
  rw [←card_neighborFinset_eq_degree,eq]; simp

theorem edges (c : Bool) : (graph c L R).edgeFinset.card =
    Fintype.card L * Fintype.card R + (if c then (Fintype.card L).choose 2 else 0) := by
  have h := (graph c L R).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp only [degree_left,degree_right,sum_const,card_univ,smul_eq_mul] at h
  cases c <;> simp at h ⊢
  · nlinarith
  · have eq : Fintype.card L * (Fintype.card L-1)=2*((Fintype.card L).choose 2) := by
      induction Fintype.card L with
      | zero => decide
      | succ i hi =>
        rw [Nat.choose_succ_succ]
        simp only [Nat.choose_one_right,Nat.add_sub_cancel]
        cases i <;> simp_all
        nlinarith
    nlinarith

end
end EdgeInducibility.TwoParts
