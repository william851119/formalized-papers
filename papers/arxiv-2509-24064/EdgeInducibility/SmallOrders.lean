import EdgeInducibility.Extrema
import Mathlib.Data.Fintype.Perm

namespace EdgeInducibility.SmallOrders
open SimpleGraph

/-- Read the strictly lower triangle of a symmetric adjacency matrix. -/
private abbrev Triangle (n : ℕ) := (i : Fin n) → Fin i.val → Bool

private def read {n : ℕ} (c : Triangle n) (i j : Fin n) : Bool :=
  if h : i < j then c j ⟨i.val,h⟩
  else if h : j < i then c i ⟨j.val,h⟩
  else false

private theorem read_symm {n : ℕ} (c : Triangle n) (i j : Fin n) : read c i j=read c j i := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · simp [read,lt,not_lt_of_ge lt.le]
  · rfl
  · simp [read,gt,not_lt_of_ge gt.le]

private def graph {n : ℕ} (c : Triangle n) : SimpleGraph (Fin n) where
  Adj i j := read c i j=true
  symm.symm i j h := (read_symm c i j) ▸ h
  loopless.irrefl _ := by simp [read]

private def bits (n m : ℕ) : Triangle n := fun i j => m.testBit (i.val.choose 2+j.val)

def pattern (n m : ℕ) := graph (bits n m)

instance (n m : ℕ) : DecidableRel (pattern n m).Adj :=
  fun i j => inferInstanceAs (Decidable (read (bits n m) i j=true))

private def Live {n : ℕ} (c : Triangle n) := ∀ i,∃ j,read c i j=true
private def Matches {n : ℕ} (c : Triangle n) (m : ℕ) :=
  ∃ e : Equiv.Perm (Fin n),∀ i j,read c i j=read (bits n m) (e i) (e j)

private instance {n : ℕ} (c : Triangle n) : Decidable (Live c) := inferInstanceAs (Decidable (∀ i,∃ j,read c i j=true))
private instance {n : ℕ} (c : Triangle n) (m : ℕ) : Decidable (Matches c m) :=
  letI : Fintype (Equiv.Perm (Fin n)) := fintypePerm
  inferInstanceAs (Decidable (∃ e : Equiv.Perm (Fin n),∀ i j,read c i j=read (bits n m) (e i) (e j)))

private theorem two : ∀ c : Triangle 2, Live c → Matches c 1 := by decide
private theorem three : ∀ c : Triangle 3, Live c → Matches c 3 ∨ Matches c 7 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem four : ∀ c : Triangle 4, Live c →
    Matches c 11 ∨ Matches c 30 ∨ Matches c 31 ∨ Matches c 33 ∨ Matches c 63 ∨ Matches c 37 ∨ Matches c 53 := by
  decide +kernel

noncomputable section
open scoped Classical

private def encode {n : ℕ} (G : SimpleGraph (Fin n)) : Triangle n :=
  fun i j => decide (G.Adj ⟨j.val,j.isLt.trans i.isLt⟩ i)

private theorem faithful {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : read (encode G) i j=true ↔ G.Adj i j := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · simp [read,lt,encode]
  · simp [read]
  · simp [read,gt,not_lt_of_ge gt.le,encode,adj_comm]

private theorem live {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ v,∃ u,G.Adj v u) : Live (encode G) := by
  intro i
  obtain ⟨j,adj⟩ := h i
  exact ⟨j,(faithful G i j).mpr adj⟩

private theorem matches_iso {n m : ℕ} (G : SimpleGraph (Fin n)) (h : Matches (encode G) m) :
    Nonempty (G ≃g pattern n m) := by
  obtain ⟨e,h⟩ := h
  exact ⟨{
    toEquiv := e
    map_rel_iff' := fun {i j} => by
      change (read (bits n m) (e i) (e j)=true) ↔ _
      rw [←h,faithful] }⟩

theorem classify_two (G : SimpleGraph (Fin 2)) (h : ∀ v,∃ u,G.Adj v u) : Nonempty (G ≃g pattern 2 1) :=
  matches_iso G (two _ (live G h))

theorem classify_three (G : SimpleGraph (Fin 3)) (h : ∀ v,∃ u,G.Adj v u) :
    Nonempty (G ≃g pattern 3 3) ∨ Nonempty (G ≃g pattern 3 7) :=
  (three _ (live G h)).imp (matches_iso G) (matches_iso G)

theorem classify_four (G : SimpleGraph (Fin 4)) (h : ∀ v,∃ u,G.Adj v u) :
    Nonempty (G ≃g pattern 4 11) ∨ Nonempty (G ≃g pattern 4 30) ∨ Nonempty (G ≃g pattern 4 31) ∨
    Nonempty (G ≃g pattern 4 33) ∨ Nonempty (G ≃g pattern 4 63) ∨ Nonempty (G ≃g pattern 4 37) ∨
    Nonempty (G ≃g pattern 4 53) := by
  have choice := four _ (live G h)
  rcases choice with h|h|h|h|h|h|h <;> solve_by_elim (maxDepth:=9) [Or.inl,Or.inr,matches_iso]

end
end EdgeInducibility.SmallOrders
