import GLS.Labels
import GLS.Incidences

/-! Equations (1)–(4) and the averaging inequality of Lemma 2. -/

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def phiTuples (t : ℕ) := labelledTuples t (touching G t)
def phiGoodTuples (t : ℕ) := labelledTuples t (phiGoodLeaves G t)
def phiBadTuples (t : ℕ) := labelledTuples t (phiBadLeaves G t)
def omegaGoodTuples (t : ℕ) := labelledTuples t (omegaLeaves G t)

theorem mem_phi_tuples {t : ℕ} (ht : 2≤t) (v : V) (x : Fin t ↪ V) :
    (v,x) ∈ phiTuples G t ↔ G.IsClique (tupleLeaves x : Finset V) ∧ ∃ i, G.Adj v (x i) := by
  simp only [phiTuples,labelledTuples,mem_filter,mem_univ,true_and,touching_iff_adj G ht,
    G.mem_cliqueFinset_iff,SimpleGraph.isNClique_iff,tupleLeaves,card_map,card_univ,Fintype.card_fin,and_true,
    mem_map]
  exact and_congr_right' ⟨fun ⟨_,⟨a,rfl⟩,h⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨x a,⟨a,rfl⟩,h⟩⟩

theorem mem_omega_good_tuples (t : ℕ) (v : V) (x : Fin t ↪ V) :
    (v,x) ∈ omegaGoodTuples G t ↔ (∀ i, G.Adj v (x i)) ∧
      ∃ i, G.IsClique ((tupleLeaves x).erase (x i) : Finset V) := by
  simp only [omegaGoodTuples,labelledTuples,mem_filter,mem_univ,true_and,omegaLeaves,mem_powersetCard,
    tupleLeaves,card_map,card_univ,Fintype.card_fin,and_true, mem_map]
  constructor
  · rintro ⟨sub,u,⟨i,eq⟩,cl⟩
    exact ⟨fun i => (G.mem_neighborFinset ..).mp (sub (mem_map.mpr ⟨i,mem_univ _,rfl⟩)),i,eq ▸ cl⟩
  · rintro ⟨adj,i,cl⟩
    refine ⟨?_,x i,⟨i,rfl⟩,cl⟩
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    exact (G.mem_neighborFinset ..).mpr (adj a)

theorem phi_tuple_partition (t : ℕ) :
    phiBadTuples G t ∪ phiGoodTuples G t = phiTuples G t ∧
      Disjoint (phiBadTuples G t) (phiGoodTuples G t) := by
  constructor
  · ext z
    simp only [phiBadTuples,phiGoodTuples,phiTuples,labelledTuples,phiBadLeaves,phiGoodLeaves,
      mem_union,mem_filter,mem_univ,true_and]
    tauto
  · apply Finset.disjoint_left.mpr
    intro z b h
    exact (mem_filter.mp (mem_filter.mp h).2).2 (mem_filter.mp (mem_filter.mp b).2).2

private theorem touching_size (t : ℕ) (v : V) (S : Finset V) (h : S ∈ touching G t v) : S.card=t :=
  (G.mem_cliqueFinset_iff.mp (mem_filter.mp h).1).2

theorem phi_tuple_count (t : ℕ) :
    (phiTuples G t).card = t.factorial*∑ v, (touching G t v).card :=
  labelled_tuples_card t _ (touching_size G t)

theorem phi_bad_bound {t : ℕ} (ht : 3≤t) :
    (phiBadTuples G t).card ≤ t.factorial*∑ v, (G.degree v).choose (t-1) := by
  rw [phiBadTuples,labelled_tuples_card t (phiBadLeaves G t) (fun v S h => touching_size G t v S (mem_filter.mp h).1)]
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun v _ => bad_centers_bound G ht v))

theorem omega_good_bound (t : ℕ) :
    (omegaGoodTuples G t).card ≤ t.factorial*∑ v, (G.degree v).choose t := by
  rw [omegaGoodTuples,labelled_tuples_card t (omegaLeaves G t) (fun _ _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)]
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun v _ => omega_leaves_bound G t v))

theorem phi_good_le_omega {t : ℕ} (ht : 3≤t) :
    (phiGoodTuples G t).card ≤ (omegaGoodTuples G t).card := by
  rw [phiGoodTuples,omegaGoodTuples,labelled_tuples_card t (phiGoodLeaves G t) (fun v S h => touching_size G t v S (mem_filter.mp h).1),
    labelled_tuples_card t (omegaLeaves G t) (fun _ _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)]
  exact Nat.mul_le_mul_left _ (good_leaves_le G ht)

/-- Chao–Dong, Lemma 2. The average uses all vertices of the finite simple graph. -/
theorem lemma_two {t : ℕ} (ht : 3≤t) :
    (∑ v : V, (touching G t v).card) ≤ ∑ v : V, (G.degree v+1).choose t := by
  have part := phi_tuple_partition G t
  have count := congrArg Finset.card part.1
  rw [Finset.card_union_of_disjoint part.2] at count
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos t)
  calc
    _ = (phiTuples G t).card := (phi_tuple_count G t).symm
    _ = (phiBadTuples G t).card + (phiGoodTuples G t).card := count.symm
    _ ≤ t.factorial * (∑ v, (G.degree v).choose (t-1)) + t.factorial * ∑ v, (G.degree v).choose t :=
      add_le_add (phi_bad_bound G ht) ((phi_good_le_omega G ht).trans (omega_good_bound G t))
    _ = _ := by
      rw [←Nat.mul_add, ←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
      exact (Nat.choose_succ_succ ..).symm

end
end GLS
