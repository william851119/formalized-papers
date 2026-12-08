import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card

namespace EvenDegeneracy
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The degree of v among the vertices that remain. -/
def neighborCount (G : SimpleGraph V) (S : Finset V) (v : V) := (S.filter (G.Adj v)).card

theorem neighborCount_insert_self (G : SimpleGraph V) (S : Finset V) (v : V) :
    neighborCount G (insert v S) v = neighborCount G S v := by
  simp [neighborCount,filter_insert]

/-- Each step deletes a vertex with even degree in the current induced graph. -/
inductive Eliminates (G : SimpleGraph V) : Finset V → Finset V → Prop
  | refl (S) : Eliminates G S S
  | step {S T} (v : V) (mem : v∈S) (legal : Even (neighborCount G S v))
      (rest : Eliminates G (S.erase v) T) : Eliminates G S T

theorem Eliminates.trans {G : SimpleGraph V} {S T R : Finset V}
    (first : Eliminates G S T) (second : Eliminates G T R) : Eliminates G S R := by
  induction first with
  | refl => exact second
  | step v mem legal _ ih => exact .step v mem legal (ih second)

/-- The stopping rule in Section 1 leaves at most two vertices. -/
def EvenDegenerateOn (G : SimpleGraph V) (S : Finset V) :=
  ∃ T, T.card ≤ 2 ∧ Eliminates G S T

def EvenDegenerate [Fintype V] (G : SimpleGraph V) := EvenDegenerateOn G univ

/-- The list form of the paper's ordering. The final two vertices have no degree condition. -/
def EvenOrder (G : SimpleGraph V) : List V → Prop
  | [] => True
  | v :: rest => (2 ≤ rest.length → Even (neighborCount G rest.toFinset v)) ∧ EvenOrder G rest

private theorem short_order (G : SimpleGraph V) (L : List V) (short : L.length ≤ 2) : EvenOrder G L := by
  induction L with
  | nil => trivial
  | cons v tail ih =>
    simp only [List.length_cons] at short
    exact ⟨fun h => by omega,ih (by omega)⟩

private theorem order_removes (G : SimpleGraph V) (L : List V) (nd : L.Nodup) (valid : EvenOrder G L) :
    EvenDegenerateOn G L.toFinset := by
  induction L with
  | nil => exact ⟨∅,by simp,.refl _⟩
  | cons v tail ih =>
    by_cases short : (v::tail).length ≤ 2
    · exact ⟨_,(List.toFinset_card_le _).trans short,.refl _⟩
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨R,hR,rest⟩ := ih unique valid.2
    have fresh : v∉tail.toFinset := by simpa using absent
    refine ⟨R,hR,.step v (by simp) ?_ ?_⟩
    · rw [List.toFinset_cons,neighborCount_insert_self]
      exact valid.1 (by simp at short; omega)
    · simpa [fresh] using rest

private theorem removal_order {G : SimpleGraph V} {S T : Finset V} (h : Eliminates G S T) (stop : T.card≤2) :
    ∃ L : List V, L.Nodup ∧ L.toFinset=S ∧ EvenOrder G L := by
  induction h with
  | refl S =>
    exact ⟨S.toList,S.nodup_toList,by simp,short_order G _ (by simpa using stop)⟩
  | @step S T v mem legal _ ih =>
    obtain ⟨L,nd,vertices,order⟩ := ih stop
    have absent : v∉L := by
      intro hv; have inSet := List.mem_toFinset.mpr hv; rw [vertices] at inSet; exact notMem_erase _ _ inSet
    have start : insert v L.toFinset=S := by rw [vertices,insert_erase mem]
    refine ⟨v::L,List.nodup_cons.mpr ⟨absent,nd⟩,by simpa using start,?_,order⟩
    intro _
    rwa [←neighborCount_insert_self G L.toFinset v,start]

/-- Equivalence of the ordering and deletion definitions of even-degeneracy. -/
theorem evenDegenerateOn_iff_order (G : SimpleGraph V) (S : Finset V) :
    EvenDegenerateOn G S ↔ ∃ L : List V, L.Nodup ∧ L.toFinset=S ∧ EvenOrder G L := by
  constructor
  · rintro ⟨T,short,h⟩
    exact removal_order h short
  · rintro ⟨L,nd,rfl,valid⟩
    exact order_removes G L nd valid

end
end EvenDegeneracy
