import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

def atMost (S : Finset α) (k : ℕ) : Finset (Finset α) :=
  (range (k+1)).biUnion (fun i => S.powersetCard i)

theorem mem_atMost {A S : Finset α} {k : ℕ} (sub : A ⊆ S) (size : A.card ≤ k) :
    A ∈ atMost S k := mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨sub,rfl⟩⟩

theorem card_atMost {S : Finset α} (pos : 1 ≤ S.card) (k : ℕ) :
    (atMost S k).card ≤ (k+1)*S.card^k := by
  calc _ ≤ ∑ i ∈ range (k+1), (S.powersetCard i).card := card_biUnion_le
       _ ≤ ∑ _i ∈ range (k+1), S.card^k := by
         apply sum_le_sum
         intro i hi
         rw [card_powersetCard]
         exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right pos (Nat.le_of_lt_succ (mem_range.mp hi)))
       _ = _ := by simp

end SmallVC
