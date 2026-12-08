import GraphPolyNormal.GraphMatrices
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

namespace GraphPolyNormal.Split
open Finset Matrix SimpleGraph
open scoped Classical
noncomputable section

/-- The first side is independent and every vertex on the second side is universal. -/
abbrev Vertex (a b : ℕ) := Option (Fin a) ⊕ Fin (b+1)

def graph (a b : ℕ) : SimpleGraph (Vertex a b) where
  Adj x y := x≠y ∧ (x.isRight ∨ y.isRight)
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem connected (a b : ℕ) : (graph a b).Connected := by
  let u : Vertex a b := .inr 0
  have reach (x) : (graph a b).Reachable x u := by
    by_cases eq : x=u
    · subst x; exact .refl u
    · exact Adj.reachable (G:=graph a b) ⟨eq,Or.inr rfl⟩
  exact ⟨fun x y=>(reach x).trans (reach y).symm⟩

theorem vertex_card (a b : ℕ) : Fintype.card (Vertex a b)=a+b+2 := by
  simp [Vertex]; omega

private theorem left_neighbors {a b : ℕ} (x : Option (Fin a)) :
    (graph a b).neighborFinset (.inl x) = univ.map (Function.Embedding.inr : Fin (b+1) ↪ Vertex a b) := by
  ext z
  cases z <;> simp [graph,Function.Embedding.inr]

private theorem right_neighbors {a b : ℕ} (j : Fin (b+1)) :
    (graph a b).neighborFinset (.inr j) = univ.erase (.inr j) := by
  ext z
  simp [graph,ne_comm]

theorem degree_left {a b : ℕ} (x : Option (Fin a)) :
    (graph a b).degree (.inl x)=b+1 := by rw [←card_neighborFinset_eq_degree,left_neighbors]; simp

theorem degree_right {a b : ℕ} (x : Fin (b+1)) :
    (graph a b).degree (.inr x)=a+b+1 := by
  rw [←card_neighborFinset_eq_degree,right_neighbors,card_erase_of_mem (mem_univ _),card_univ,vertex_card]
  omega

theorem edge_count (a b : ℕ) :
    2*(graph a b).edgeFinset.card=(a+1)*(b+1)+(b+1)*(a+b+1) := by
  rw [←sum_degrees_eq_twice_card_edges,Fintype.sum_sum_type]
  simp [degree_left,degree_right]

theorem lap_left {a b : ℕ} (v : Vertex a b→ℝ) (x : Option (Fin a)) :
    ((graph a b).lapMatrix ℝ *ᵥ v) (.inl x)=((b:ℝ)+1)*v (.inl x)-∑j,v (.inr j) := by
  rw [lapMatrix_mulVec_apply,degree_left,left_neighbors,sum_map]
  simp

theorem lap_right {a b : ℕ} (v : Vertex a b→ℝ) (x : Fin (b+1)) :
    ((graph a b).lapMatrix ℝ *ᵥ v) (.inr x)=((a:ℝ)+b+2)*v (.inr x)-∑z,v z := by
  rw [lapMatrix_mulVec_apply,degree_right,right_neighbors]
  have sum := sum_erase_add univ v (mem_univ (.inr x))
  push_cast
  linarith

end
end GraphPolyNormal.Split
