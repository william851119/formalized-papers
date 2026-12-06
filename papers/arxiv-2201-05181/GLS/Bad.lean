import GLS.Basic

/-! Equation (2), before ordering the clique vertices. -/

namespace GLS
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bad_centers_bound (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (_ht : 3 ≤ t) (v : V) :
    ((touching G t v).filter fun S ↦ v ∈ S).card ≤ (G.degree v).choose (t-1) := by
  classical
  rw [← G.card_neighborFinset_eq_degree v, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun S ↦ S.erase v)
  · intro S hS
    obtain ⟨hS,hv⟩ := Finset.mem_filter.mp hS
    have cl := G.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hS).1
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, by rw [Finset.card_erase_of_mem hv,cl.card_eq]⟩
    intro w hw
    exact (G.mem_neighborFinset v w).mpr (cl.isClique hv (Finset.mem_of_mem_erase hw)
      (Finset.ne_of_mem_erase hw).symm)
  · intro S hS T hT he
    simpa only [Finset.insert_erase (Finset.mem_filter.mp hS).2,
      Finset.insert_erase (Finset.mem_filter.mp hT).2] using congrArg (insert v) he

end GLS
