import GLS.Deletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
universe u

/-- Lemma 2 supplies a neighborhood whose removal loses at most its own complete-graph count. -/
theorem exists_good_vertex {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (avg : ∑ v : V, (touching G t v).card ≤ ∑ v : V, (G.degree v+1).choose t) :
    ∃ v : V, (touching G t v).card ≤ (G.degree v+1).choose t := by
  by_contra! h
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ h v).not_ge avg

/-- The source induction from the averaged clique-neighborhood inequality. -/
theorem bound_from_average (t Δ : ℕ) (ht : 0<t)
    (average : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ∑ v : W, (touching H t v).card ≤ ∑ v : W, (H.degree v+1).choose t)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v≤Δ) : (G.cliqueFinset t).card ≤ extremalCount (Δ+1) t (Fintype.card V) := by
  suffices all : ∀ n, ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W=n → (∀ w, H.degree w ≤ Δ) → (H.cliqueFinset t).card ≤ extremalCount (Δ+1) t n by
    exact all _ V G rfl deg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W fin dec H adj card maxDeg
    cases isEmpty_or_nonempty W with
    | inl emp =>
      letI := emp
      have z : n=0 := by simpa using card.symm
      subst n
      exact H.card_cliqueFinset_le.trans (by simp [extremalCount])
    | inr nonemp =>
      letI := nonemp
      obtain ⟨v,hv⟩ := exists_good_vertex H t (average W H)
      let S := outside H v
      have ct : Fintype.card S+(H.degree v+1)=n := (card_deletion H v).trans card
      have small : Fintype.card S < n := by omega
      have smaller := ih _ small S (H.induce S) rfl (fun w ↦ (degree_induce_le H S w).trans (maxDeg w.val))
      rw [clique_deletion H t v,← ct]
      calc
        _ ≤ extremalCount (Δ+1) t (Fintype.card S)+(H.degree v+1).choose t := by
          rw [Nat.add_comm]
          exact Nat.add_le_add smaller hv
        _ ≤ _ := extremalCount_add_piece _ _ _ _ (by omega) ht (by have := maxDeg v; omega)

end
end GLS
