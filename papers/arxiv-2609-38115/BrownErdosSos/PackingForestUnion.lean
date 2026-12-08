import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace BrownErdosSos.Packing
open SimpleGraph
open scoped Classical

private theorem walk_preserves {α β : Type*} {G : SimpleGraph α} (label : α→β)
    (step : ∀ {x y},G.Adj x y→label x=label y) {x y : α} (p : G.Walk x y) :
    label x=label y := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (step e).trans ih

/-- Gluing forests along a connected common subgraph preserves acyclicity.
Vertices isolated in either forest have no effect on the gluing. -/
theorem forest_union {α : Type*} [Finite α] (G H : SimpleGraph α) (fg : G.IsAcyclic)
    (fh : H.IsAcyclic) (root : α)
    (glue : ∀x,x∈G.support → x∈H.support → (G ⊓ H).Reachable root x) :
    (G ⊔ H).IsAcyclic := by
  classical
  letI := Fintype.ofFinite α
  induction hsize : Nat.card H.edgeSet using Nat.strong_induction_on generalizing H with
  | h size ih =>
    by_cases sub : H≤G
    · simpa only [sup_eq_left.mpr sub] using fg
    have extra : ∃u v,H.Adj u v ∧ ¬G.Adj u v := by
      by_contra! all
      exact sub (fun {u v} e=>all u v e)
    obtain ⟨u,v,edge,missing⟩ := extra
    let K := H.deleteEdges {s(u,v)}
    have le : K≤H := H.deleteEdges_le _
    have strict : K<H := lt_of_le_of_ne le (by
      intro eq
      have bad : K.Adj u v := eq ▸ edge
      simp [K] at bad)
    have sm : Nat.card K.edgeSet<size := by
      rw [←hsize,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card,←edgeFinset_card]
      exact Finset.card_lt_card (edgeFinset_strict_mono strict)
    have retained : G ⊓ H≤K := by
      intro x y hit
      refine deleteEdges_adj.mpr ⟨hit.2,?_⟩
      intro eq
      change s(x,y)=s(u,v) at eq
      have mem : s(x,y)∈G.edgeSet := hit.1
      exact missing (G.mem_edgeSet.mp (eq ▸ mem))
    have shared (x : α) (xg : x∈G.support) (xh : x∈H.support) :
        K.Reachable root x := (glue x xg xh).mono retained
    have ac : (G ⊔ K).IsAcyclic := ih _ sm K (fh.anti le)
      (fun x xg xk=>(glue x xg (support_mono le xk)).mono (le_inf inf_le_left retained)) rfl
    let tag (x : α) := if x∈G.support then K.connectedComponentMk root else K.connectedComponentMk x
    have tagH (x : α) (xh : x∈H.support) : tag x=K.connectedComponentMk x := by
      by_cases xg : x∈G.support
      · simpa [tag,xg] using ConnectedComponent.sound (shared x xg xh)
      · simp [tag,xg]
    have step {x y : α} (e : (G ⊔ K).Adj x y) : tag x=tag y := by
      rcases e with g|k
      · simp [tag,g.mem_support_left,g.mem_support_right]
      · rw [tagH x (le k).mem_support_left,tagH y (le k).mem_support_right]
        exact ConnectedComponent.sound k.reachable
    have blocked : ¬(G ⊔ K).Reachable u v := by
      rintro ⟨walk⟩
      have eq := walk_preserves tag step walk
      rw [tagH u edge.mem_support_left,tagH v edge.mem_support_right] at eq
      exact (isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp fh edge)) (ConnectedComponent.exact eq)
    have restore : K ⊔ SimpleGraph.edge u v=H := by
      apply edgeSet_injective
      simp only [K,edgeSet_sup,edgeSet_deleteEdges,edgeSet_edge_of_ne edge.ne]
      exact Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr edge)
    rw [←restore,←sup_assoc]
    exact ac.sup_edge_of_not_reachable blocked

end BrownErdosSos.Packing
