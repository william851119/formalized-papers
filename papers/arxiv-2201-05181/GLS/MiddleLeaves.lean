import GLS.Basic
import Mathlib.Tactic.FinCases

/-! The middle case on p. 4 drops the missed vertex from the leaf list. -/

namespace GLS
open Finset SimpleGraph

/-- The printed middle-case set equality, specialized to t=3 and four vertices. -/
def printedMiddleLeaves : Prop :=
  ∀ (G : SimpleGraph (Fin 4)) (S : Finset (Fin 4)) (u w z : Fin 4),
    S.card=3 → u∉S → G.IsClique S → w∈S → z∈S →
    G.Adj u w → ¬ G.Adj u z → (∀ x ∈ S, x ≠ z → G.Adj u x) →
    (insert u S).erase w = ((insert u S).erase z).erase w

/-- In K₄ with the edge 0–3 removed, take the clique {0,1,2}, extra vertex
3, and center 1. Vertex 0 belongs to the tuple of leaves. -/
theorem refute_printedMiddleLeaves : ¬printedMiddleLeaves := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ a ≠ b ∧ ¬((a=0 ∧ b=3) ∨ (a=3 ∧ b=0))
      symm := by intro a b h; grind
      loopless := ⟨fun a h ↦ h.1 rfl⟩ }
  intro h
  have cl : G.IsClique ({0,1,2} : Finset (Fin 4)) := by
    intro x hx y hy xy
    change x ≠ y ∧ _
    fin_cases x <;> fin_cases y <;> simp_all
  have fail := h G {0,1,2} 3 1 0 (by decide) (by decide) cl (by decide) (by decide)
    (by decide +revert) (by decide +revert) (by intro x hx hn; fin_cases x <;> simp_all [G])
  have hz : (0 : Fin 4) ∈ (insert 3 ({0,1,2} : Finset (Fin 4))).erase 1 := by decide
  rw [fail] at hz
  simp at hz

/-- The true leaf set keeps all vertices other than the distinguished center,
and is a t-element set even when one clique vertex misses the extra vertex. -/
theorem middle_leaves {V : Type*} [DecidableEq V] (S : Finset V) (u w z : V)
    (hu : u∉S) (hw : w∈S) (hz : z∈S) (hzw : z≠w) :
    z ∈ (insert u S).erase w ∧ ((insert u S).erase w).card=S.card ∧
      (insert u S).erase w ≠ ((insert u S).erase z).erase w := by
  have mem : z∈(insert u S).erase w := Finset.mem_erase.mpr ⟨hzw,Finset.mem_insert_of_mem hz⟩
  refine ⟨mem,by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hw),Finset.card_insert_of_notMem hu]; omega,?_⟩
  intro he
  exact (Finset.notMem_erase z (insert u S)) (Finset.mem_of_mem_erase (he ▸ mem))

end GLS
