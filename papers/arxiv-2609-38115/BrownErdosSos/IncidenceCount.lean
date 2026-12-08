import BrownErdosSos.IncidenceCycle
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace BrownErdosSos
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X]

theorem incidence_count (marks : I→Finset X) :
    ∑i,(marks i).card=(incidenceGraph (fun i x=>x∈marks i)).edgeFinset.card := by
  let G := incidenceGraph (fun i x=>x∈marks i)
  let L : Finset (I⊕X) := (univ : Finset I).map Embedding.inl
  let D : Finset (I⊕X) := (univ : Finset X).map Embedding.inr
  have split : G.IsBipartiteWith L D := by
    refine ⟨Finset.disjoint_coe.mpr (disjoint_map_inl_map_inr ..),?_⟩
    intro a b adj
    cases a <;> cases b <;> simp_all [L,D,G,incidenceGraph,incidenceAdj]
  have neighbors (i : I) : G.neighborFinset (.inl i)=(marks i).map Embedding.inr := by
    ext a; cases a <;> simp [G,incidenceGraph,incidenceAdj,mem_neighborFinset,mem_map]
  have degree (i : I) : G.degree (.inl i)=(marks i).card := by
    rw [← card_neighborFinset_eq_degree,neighbors,card_map]
  have count := isBipartiteWith_sum_degrees_eq_card_edges split
  rw [show L=(univ : Finset I).map Embedding.inl from rfl,sum_map] at count
  change ∑ i,G.degree (.inl i)=G.edgeFinset.card at count
  simpa only [degree] using count

theorem incidence_forest_bound (marks : I→Finset X)
    (forest : (incidenceGraph (fun i x=>x∈marks i)).IsAcyclic) :
    ∑i,(marks i).card ≤ Fintype.card I+Fintype.card X := by
  cases isEmpty_or_nonempty (I⊕X) with
  | inl empty =>
    letI : IsEmpty I := ⟨fun i=>empty.false (.inl i)⟩
    simp
  | inr inhabited =>
    let G := incidenceGraph (fun i x=>x∈marks i)
    obtain ⟨T,le,_,tree⟩ := (connected_top (V:=I⊕X)).exists_isTree_le_of_le_of_isAcyclic
      (show G≤⊤ from le_top) forest
    have count := tree.card_edgeFinset
    have bound := card_le_card (edgeFinset_mono le)
    rw [Fintype.card_sum] at count
    rw [incidence_count]
    exact bound.trans (by omega)

end
end BrownErdosSos
