import EvenDegeneracy.Removal
import Mathlib.Data.Finset.Max

namespace EvenDegeneracy.UW

open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

inductive Move (V : Type*) where
  | alone
  | pair (helper : V)
  | failed
  deriving DecidableEq

/-- The state immediately before the pivot is queried, the tested block and the outcome. -/
structure Round (V : Type*) where
  pivot : V
  remaining : Finset V
  used : ℕ
  tested : Finset V
  move : Move V

def blockAt (blocks : Fin s → Finset V) (hs : 0 < s) (q : ℕ) :=
  blocks ⟨q % s, Nat.mod_lt _ hs⟩

def candidates (G : SimpleGraph V) (S tested : Finset V) (u : V) : Finset V :=
  tested.filter fun w => G.Adj u w ∧ Even (neighborCount G S w)

/-- Definition 4.1. The first helper belongs to block 0, the second to block 1, and so on. -/
def round (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0 < s)
    (S : Finset V) (q : ℕ) (u : V) : Round V :=
  if Even (neighborCount G S u) then ⟨u,S,q,∅,.alone⟩
  else
    let tested := blockAt blocks hs q ∩ S
    let good := candidates G S tested u
    ⟨u,S,q,tested,if h : good.Nonempty then .pair (good.min' h) else .failed⟩

theorem round_alone_iff (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) :
    (round G blocks hs S q u).move = .alone ↔ Even (neighborCount G S u) := by
  unfold round
  split <;> simp_all only
  split <;> simp

theorem round_failed_iff (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) :
    (round G blocks hs S q u).move = .failed ↔
      ¬Even (neighborCount G S u) ∧
        ¬(candidates G S (blockAt blocks hs q ∩ S) u).Nonempty := by
  unfold round
  split <;> simp_all only [not_true_eq_false, false_and, not_false_eq_true, true_and]
  · simp
  · split <;> simp_all

theorem round_pair_spec (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u w : V) (h : (round G blocks hs S q u).move = .pair w) :
    ¬Even (neighborCount G S u) ∧ w ∈ blockAt blocks hs q ∧ w ∈ S ∧
      G.Adj u w ∧ Even (neighborCount G S w) ∧
      ∀ v ∈ candidates G S (blockAt blocks hs q ∩ S) u, w ≤ v := by
  unfold round at h
  split at h
  · contradiction
  · rename_i odd
    dsimp only at h
    split at h
    · rename_i nonempty
      injection h with eq
      subst w
      have mem := Finset.min'_mem _ nonempty
      change _ ∈ candidates G S (blockAt blocks hs q ∩ S) u at mem
      obtain ⟨⟨block,live⟩,adj,even⟩ := (by simpa [candidates] using mem :
        (_ ∈ blockAt blocks hs q ∧ _ ∈ S) ∧ G.Adj u _ ∧ Even (neighborCount G S _))
      exact ⟨odd,block,live,adj,even,fun v hv => Finset.min'_le _ _ hv⟩
    · contradiction

def Round.deleted (r : Round V) : List V :=
  match r.move with
  | .alone => [r.pivot]
  | .pair w => [w,r.pivot]
  | .failed => []

@[simp] theorem round_pivot (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) : (round G blocks hs S q u).pivot = u := by
  unfold round; split <;> rfl

@[simp] theorem round_remaining (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) : (round G blocks hs S q u).remaining = S := by
  unfold round; split <;> rfl

@[simp] theorem round_used (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) : (round G blocks hs S q u).used = q := by
  unfold round; split <;> rfl

theorem round_tested (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) :
    (round G blocks hs S q u).tested = if Even (neighborCount G S u) then ∅
      else blockAt blocks hs q ∩ S := by
  unfold round; split <;> rfl

/-- The transcript records all attempted rounds, including the last round on failure. -/
def trace (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s) :
    Finset V → ℕ → List V → List (Round V)
  | _, _, [] => []
  | S, q, u::us =>
    let r := round G blocks hs S q u
    r :: match r.move with
      | .alone => trace G blocks hs (S.erase u) q us
      | .pair w => trace G blocks hs ((S.erase w).erase u) (q+1) us
      | .failed => []

def removed (tr : List (Round V)) : List V := tr.flatMap Round.deleted

def Succeeds (tr : List (Round V)) : Prop := ∀ r ∈ tr, r.move ≠ .failed

inductive Deletes (G : SimpleGraph V) : Finset V → List V → Finset V → Prop
  | nil (S) : Deletes G S [] S
  | cons {S xs T} (v : V) (mem : v∈S) (legal : Even (neighborCount G S v))
      (rest : Deletes G (S.erase v) xs T) : Deletes G S (v::xs) T

theorem Deletes.eliminates {G : SimpleGraph V} {S T : Finset V} {xs : List V}
    (h : Deletes G S xs T) : Eliminates G S T := by
  induction h with
  | nil => exact .refl _
  | cons v mem legal _ ih => exact .step v mem legal ih

theorem neighborCount_erase_adj (G : SimpleGraph V) (S : Finset V) {u w : V}
    (hw : w∈S) (adj : G.Adj u w) :
    neighborCount G (S.erase w) u + 1 = neighborCount G S u := by
  unfold neighborCount
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hw,adj⟩)

end
end EvenDegeneracy.UW
