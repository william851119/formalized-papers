import GLS.Basic
import GLS.Convexity

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Set V := {w | w ∉ closed G v}

theorem card_closed (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closed G v).card=G.degree v+1 := by simp [closed]

theorem card_deletion (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card (outside G v)+(G.degree v+1)=Fintype.card V := by
  rw [← card_closed,← Nat.card_eq_fintype_card]
  change Nat.card {x : V // x ∉ closed G v} + _ = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_coe,Nat.sub_add_cancel (card_le_univ _)]

theorem degree_induce_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (x : S) :
    (G.induce S).degree x ≤ G.degree x.val := by
  classical
  have h := congrArg Finset.card (G.map_neighborFinset_induce (s:=S) x)
  simp only [card_map] at h
  exact h.trans_le (card_le_card inter_subset_left)

/-- Partition the t-cliques according as they meet the deleted closed neighborhood. -/
theorem clique_deletion (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (v : V) :
    (G.cliqueFinset t).card = (touching G t v).card + ((G.induce (outside G v)).cliqueFinset t).card := by
  classical
  let S:=outside G v
  let incl:=Function.Embedding.subtype (· ∈ S)
  let good:=(G.cliqueFinset t).filter (fun s ↦ Disjoint s (closed G v))
  have ids : ((G.induce S).cliqueFinset t).map (Finset.mapEmbedding incl).toEmbedding=good := by
    ext s
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp h
      have hc:=mem_cliqueFinset_iff.mp hb
      change b.map incl ∈ (G.cliqueFinset t).filter _
      apply mem_filter.mpr
      refine ⟨mem_cliqueFinset_iff.mpr ⟨?_,(card_map _).trans hc.card_eq⟩,?_⟩
      · intro x hx y hy ne
        obtain ⟨x',hx',rfl⟩:=Finset.mem_map.mp hx
        obtain ⟨y',hy',rfl⟩:=Finset.mem_map.mp hy
        exact hc.isClique hx' hy' (fun eq ↦ ne (congrArg incl eq))
      · apply Finset.disjoint_left.mpr
        intro x hx
        obtain ⟨x',_,rfl⟩:=Finset.mem_map.mp hx
        exact x'.property
    · intro h
      obtain ⟨hs,hd⟩:=mem_filter.mp h
      let b:=s.subtype (· ∈ S)
      have eq : b.map incl=s := Finset.subtype_map_of_mem (fun x hx ↦ Finset.disjoint_left.mp hd hx)
      refine mem_map.mpr ⟨b,mem_cliqueFinset_iff.mpr ⟨?_,?_⟩,eq⟩
      · intro x hx y hy ne
        exact (mem_cliqueFinset_iff.mp hs).isClique (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
          (fun eq ↦ ne (Subtype.ext eq))
      · rw [← (mem_cliqueFinset_iff.mp hs).card_eq, ← eq,card_map]
  have size := congrArg Finset.card ids
  rw [card_map] at size
  rw [size]
  simpa [good,touching,Nat.add_comm] using (Finset.card_filter_add_card_filter_not
    (s:=G.cliqueFinset t) (p:=fun s ↦ Disjoint s (closed G v))).symm

end
end GLS
