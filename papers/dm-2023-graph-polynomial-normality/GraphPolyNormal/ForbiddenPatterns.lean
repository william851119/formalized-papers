import GraphPolyNormal.CountApplications

namespace GraphPolyNormal
open Finset SimpleGraph Filter Asymptotics
open scoped Classical

theorem clawFree_iff_no_induced_star {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ClawFree G ↔ ¬∃ v : V, ∃ U : Finset V,U.card=3 ∧ G.IsIndepSet U ∧ ∀w∈U,G.Adj v w := by
  constructor
  · rintro free ⟨v,U,three,ind,adj⟩
    have bound := free v U ind adj
    omega
  · intro absent v U ind adj
    by_contra! large
    obtain ⟨T,sub,three⟩ := exists_subset_card_eq (show 3≤U.card by omega)
    exact absent ⟨v,T,three,ind.mono sub,fun w hw=>adj w (sub hw)⟩

/-- An induced triangle together with a fourth vertex adjacent to none of its
vertices becomes an induced claw in the complement. -/
theorem no_triangle_and_isolate_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (¬∃ v : V, ∃ U : Finset V,U.card=3 ∧ G.IsClique U ∧ v∉U ∧ ∀w∈U,¬G.Adj v w) ↔
      ClawFree Gᶜ := by
  rw [clawFree_iff_no_induced_star]
  apply not_congr
  constructor
  · rintro ⟨v,U,three,cl,absent,off⟩
    exact ⟨v,U,three,by simpa using cl,fun w hw=>⟨fun h=>absent (h ▸ hw),off w hw⟩⟩
  · rintro ⟨v,U,three,ind,adj⟩
    exact ⟨v,U,three,by simpa using ind,fun hv=>(adj v hv).ne rfl,fun w hw=>(adj w hw).2⟩

end GraphPolyNormal
