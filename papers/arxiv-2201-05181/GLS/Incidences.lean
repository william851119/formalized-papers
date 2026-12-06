import GLS.Fibers
import GLS.Bad
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Re-index the unlabelled clique incidences by their centers and by their full support. -/

namespace GLS
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable section
open scoped Classical

def phiGoodLeaves (t : ℕ) (v : V) : Finset (Finset V) :=
  (touching G t v).filter (fun S => v ∉ S)

def phiBadLeaves (t : ℕ) (v : V) : Finset (Finset V) :=
  (touching G t v).filter (fun S => v ∈ S)

def omegaLeaves (t : ℕ) (v : V) : Finset (Finset V) :=
  ((G.neighborFinset v).powersetCard t).filter (fun S => ∃ u ∈ S, G.IsClique (S.erase u : Finset V))

theorem touching_iff_adj {t : ℕ} (ht : 2≤t) (v : V) (S : Finset V) :
    S ∈ touching G t v ↔ S ∈ G.cliqueFinset t ∧ ∃ u ∈ S, G.Adj v u := by
  rw [touching,mem_filter,Finset.not_disjoint_iff]
  constructor
  · rintro ⟨cl,u,hu,adj⟩
    rcases mem_insert.mp adj with rfl | edge
    · have card := (G.mem_cliqueFinset_iff.mp cl).2
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(S.erase u).card by rw [card_erase_of_mem hu]; omega)
      exact ⟨cl,x,mem_of_mem_erase hx,(G.mem_cliqueFinset_iff.mp cl).1 hu
        (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm⟩
    · exact ⟨cl,u,hu,(G.mem_neighborFinset _ _).mp edge⟩
  · rintro ⟨cl,u,hu,adj⟩
    exact ⟨cl,u,hu,mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr adj)⟩

theorem phi_leaf_iff {t : ℕ} (ht : 2≤t) (v : V) (S : Finset V) :
    S ∈ phiGoodLeaves G t v ↔ v ∉ S ∧ S.card=t ∧ v ∈ phiCenters G (insert v S) := by
  rw [phiGoodLeaves,mem_filter,touching_iff_adj G ht]
  constructor
  · rintro ⟨⟨cl,h⟩,hv⟩
    refine ⟨hv,(G.mem_cliqueFinset_iff.mp cl).2,?_⟩
    simpa only [phiCenters,mem_filter,mem_insert_self,true_and,erase_insert hv]
      using And.intro (G.mem_cliqueFinset_iff.mp cl).1 h
  · rintro ⟨hv,size,h⟩
    simp only [phiCenters,mem_filter,mem_insert_self,true_and,erase_insert hv] at h
    exact ⟨⟨G.mem_cliqueFinset_iff.mpr ⟨h.1,size⟩,h.2⟩,hv⟩

theorem omega_leaf_iff (t : ℕ) (v : V) (S : Finset V) :
    S ∈ omegaLeaves G t v ↔ v ∉ S ∧ S.card=t ∧ v ∈ omegaCenters G (insert v S) := by
  rw [omegaLeaves,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,size⟩,h⟩
    have hv : v ∉ S := fun hv => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (sub hv))
    refine ⟨hv,size,?_⟩
    simpa only [omegaCenters,mem_filter,mem_insert_self,true_and,erase_insert hv]
      using And.intro (fun x (hx : x ∈ S) => (G.mem_neighborFinset _ _).mp (sub hx)) h
  · rintro ⟨hv,size,h⟩
    simp only [omegaCenters,mem_filter,mem_insert_self,true_and,erase_insert hv] at h
    exact ⟨⟨fun x hx => (G.mem_neighborFinset _ _).mpr (h.1 _ hx),size⟩,h.2⟩

private theorem reindex_leaves (t : ℕ) (family : V → Finset (Finset V)) (centers : Finset V → Finset V)
    (sub : ∀ H, centers H ⊆ H) (proper : ∀ v S, S ∈ family v ↔
      v ∉ S ∧ S.card=t ∧ v ∈ centers (insert v S)) :
    ∑ v, (family v).card = ∑ H ∈ univ.powersetCard (α:=V) (t+1), (centers H).card := by
  let U := univ.powersetCard (α:=V) (t+1)
  have one (v : V) : (family v).card = (U.filter fun H => v ∈ centers H).card := by
    refine Finset.card_bij' (fun S _ => insert v S) (fun H _ => H.erase v) ?_ ?_ ?_ ?_
    · intro S h
      obtain ⟨hv, size, center⟩ := (proper _ _).mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hv,size]⟩,center⟩
    · intro H h
      obtain ⟨hu, center⟩ := mem_filter.mp h
      have hv := sub H center
      exact (proper _ _).mpr ⟨notMem_erase _ _, by rw [card_erase_of_mem hv,(mem_powersetCard.mp hu).2]; omega,
        by simpa [insert_erase hv] using center⟩
    · intro S h
      exact erase_insert ((proper _ _).mp h).1
    · intro H h
      exact insert_erase (sub _ (mem_filter.mp h).2)
  simp_rw [one,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  simp

theorem phi_good_support_sum {t : ℕ} (ht : 2≤t) :
    ∑ v, (phiGoodLeaves G t v).card =
      ∑ H ∈ univ.powersetCard (α:=V) (t+1), (phiCenters G H).card :=
  reindex_leaves t _ _ (fun _ => filter_subset ..) (phi_leaf_iff G ht)

theorem omega_support_sum (t : ℕ) :
    ∑ v, (omegaLeaves G t v).card =
      ∑ H ∈ univ.powersetCard (α:=V) (t+1), (omegaCenters G H).card :=
  reindex_leaves t _ _ (fun _ => filter_subset ..) (omega_leaf_iff G t)

theorem good_leaves_le {t : ℕ} (ht : 3≤t) :
    ∑ v, (phiGoodLeaves G t v).card ≤ ∑ v, (omegaLeaves G t v).card := by
  rw [phi_good_support_sum G (by omega : 2≤t),omega_support_sum]
  exact Finset.sum_le_sum (fun H h => centers_le G ht H (mem_powersetCard.mp h).2)

theorem omega_leaves_bound (t : ℕ) (v : V) :
    (omegaLeaves G t v).card ≤ (G.degree v).choose t := by
  apply (card_le_card (filter_subset ..)).trans_eq
  simp

end
end GLS
