import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

namespace VertexMinor
open SimpleGraph
variable {V : Type*}

/-- Local complementation at the specified vertex. -/
def localCompl (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ ¬(G.Adj v x ∧ G.Adj v y))
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rw [G.adj_comm y x]
    exact h.2.trans (not_congr and_comm)
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem localCompl_adj (G : SimpleGraph V) {v x y : V} (ne : x≠y) :
    (localCompl G v).Adj x y ↔ (G.Adj x y ↔ ¬(G.Adj v x ∧ G.Adj v y)) :=
  and_iff_right ne

@[simp] theorem at_pivot (G : SimpleGraph V) (v x : V) :
    (localCompl G v).Adj v x ↔ G.Adj v x := by
  by_cases eq : v=x
  · subst x; simp
  · simp [localCompl_adj G eq]

@[simp] theorem twice (G : SimpleGraph V) (v : V) : localCompl (localCompl G v) v=G := by
  classical
  ext x y
  by_cases eq : x=y
  · subst y; simp
  · rw [localCompl_adj _ eq,localCompl_adj _ eq,at_pivot,at_pivot]
    tauto

/-- Complement in the order in which the pivots occur in the list. -/
def atVertices (G : SimpleGraph V) (pivots : List V) : SimpleGraph V :=
  pivots.foldl localCompl G

@[simp] theorem atVertices_nil (G : SimpleGraph V) : atVertices G []=G := rfl

@[simp] theorem atVertices_cons (G : SimpleGraph V) (v : V) (vs : List V) :
    atVertices G (v::vs)=atVertices (localCompl G v) vs := rfl

theorem atVertices_append (G : SimpleGraph V) (a b : List V) :
    atVertices G (a++b)=atVertices (atVertices G a) b := List.foldl_append ..

/-- A vertex-minor on a prescribed labelled set, after all deletions are put last. -/
def MinorOn (G : SimpleGraph V) (S : Set V) (H : SimpleGraph S) : Prop :=
  ∃ pivots : List V, (atVertices G pivots).induce S=H

/-- Universality quantifies over all labelled graphs on each specified k-set. -/
def Universal (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card=k → ∀ H : SimpleGraph (↥S), MinorOn G (S:Set V) H

theorem minor_of_complements {G : SimpleGraph V} {S : Set V} {H : SimpleGraph S}
    (a : List V) (h : MinorOn (atVertices G a) S H) : MinorOn G S H := by
  obtain ⟨b,hb⟩ := h
  exact ⟨a++b,by rwa [atVertices_append]⟩

end VertexMinor
