import EntropyTuran.Stars
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic

namespace EntropyTuran
open Finset SimpleGraph
open scoped BigOperators

noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Read the sample from right to left. A successful center sees all earlier vertices. -/
def centers [DecidableEq V] : (n : ℕ) → (Fin n → V) → Finset V
  | 0, _ => ∅
  | n + 1, x =>
    let s := centers n (Fin.tail x)
    if ∀ j, G.Adj (x 0) (Fin.tail x j) then insert (x 0) s else s

variable [DecidableEq V]

omit [Fintype V] in
theorem centers_mem_sample (n : ℕ) (x : Fin n → V) {v : V}
    (hv : v ∈ centers G n x) : ∃ i, x i = v := by
  induction n with
  | zero => simp [centers] at hv
  | succ n ih =>
    simp only [centers] at hv
    split at hv
    · rcases mem_insert.mp hv with rfl | h
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := ih (Fin.tail x) h
        exact ⟨i.succ, hi⟩
    · obtain ⟨i, hi⟩ := ih (Fin.tail x) hv
      exact ⟨i.succ, hi⟩

omit [Fintype V] in
theorem centers_clique (n : ℕ) (x : Fin n → V) : G.IsClique (centers G n x) := by
  induction n with
  | zero => simp [centers]
  | succ n ih =>
    simp only [centers]
    split
    next fits =>
      rw [coe_insert, isClique_insert]
      refine ⟨ih _,fun b hb _ => ?_⟩
      obtain ⟨i,rfl⟩ := centers_mem_sample G _ _ hb
      exact fits i
    next => exact ih _

omit [Fintype V] in
theorem center_count_le {r : ℕ} (free : G.CliqueFree (r+1)) (n : ℕ) (x : Fin n → V) :
    (centers G n x).card ≤ r := by
  by_contra! h
  exact free.mono h _ ⟨centers_clique G n x,rfl⟩

omit [Fintype V] in
theorem center_count_cons (n : ℕ) (v : V) (x : Fin n → V) :
    (centers G (n+1) (Fin.cons v x)).card =
      (centers G n x).card + if ∀ i, G.Adj v (x i) then 1 else 0 := by
  simp only [centers, Fin.cons_zero, Fin.tail_cons]
  split
  next fits =>
    apply card_insert_of_notMem
    intro hv
    obtain ⟨i,hi⟩ := centers_mem_sample G n x hv
    exact (fits i).ne hi.symm
  next => simp

omit [DecidableEq V] in
/-- Summing the indicator over samples at a fixed center counts all star maps with that center. -/
theorem sum_center_indicator (n : ℕ) (v : V) :
    ∑ x : Fin n → V, (if ∀ i, G.Adj v (x i) then 1 else 0 : ℕ) = G.degree v ^ n := by
  let e : {x : Fin n → V // ∀ i, G.Adj v (x i)} ≃ (Fin n → G.neighborSet v) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count := Fintype.card_congr e
  simpa [Fintype.card_subtype, G.card_neighborSet_eq_degree, sum_boole] using count

/-- Add the last center and sum the same identity over all uniformly sampled words. -/
theorem total_centers_succ (n : ℕ) :
    ∑ x : Fin (n+1) → V, (centers G (n+1) x).card =
      Fintype.card V * (∑ x : Fin n → V, (centers G n x).card) + Nat.card (star n →g G) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V)).sum_comp
    (fun x => (centers G (n+1) x).card), Fintype.sum_prod_type]
  change (∑ v : V, ∑ x : Fin n → V, (centers G (n+1) (Fin.cons v x)).card) = _
  simp only [center_count_cons, Finset.sum_add_distrib, sum_center_indicator, starHom_count]
  simp

end
end EntropyTuran
