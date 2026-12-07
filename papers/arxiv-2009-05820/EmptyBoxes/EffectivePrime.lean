import EmptyBoxes.PrimeBases

namespace EmptyBoxes
open Nat

private def baseIndex (d : ℕ) (i : Fin d) := (if d=3 then d+1 else d)+i.val

def computeBasePrime (d : ℕ) (i : Fin d) : ℕ :=
  ((List.range (max 27 (d^3)+1)).find? (fun t => t.Prime ∧ Nat.count Nat.Prime t=baseIndex d i)).getD 2

/-- The finite prime search implements the paper's choice of bases. -/
@[csimp] theorem basePrime_computable : @basePrime=computeBasePrime := by
  funext d i
  have small : basePrime d i≤max 27 (d^3) := by
    by_cases hd : 3≤d
    · exact (basePrime_le_cube hd i).trans (le_max_right ..)
    · have t : basePrime d i<28 := by
        apply Nat.nth_lt_of_lt_count
        have h : 4≤Nat.primeCounting 27 := by decide
        change (if d=3 then d+1 else d)+i.val < Nat.primeCounting 27
        rw [if_neg (by omega)]
        omega
      exact le_trans (by omega : basePrime d i≤27) (le_max_left ..)
  let test (t : ℕ) : Bool := decide (t.Prime ∧ Nat.count Nat.Prime t=baseIndex d i)
  have target : test (basePrime d i) := by
    simp only [test,decide_eq_true_eq]
    exact ⟨basePrime_prime d i,Nat.count_nth_of_infinite Nat.infinite_setOf_prime _⟩
  change basePrime d i=((List.range _).find? test).getD 2
  cases h : (List.range (max 27 (d^3)+1)).find? test with
  | none =>
    have no := List.find?_eq_none.mp h _ (List.mem_range.mpr (by omega : basePrime d i<max 27 (d^3)+1))
    exact False.elim (no target)
  | some t =>
    have yes := List.find?_some h
    change decide (t.Prime ∧ Nat.count Nat.Prime t=baseIndex d i)=true at yes
    obtain ⟨prime,idx⟩ := of_decide_eq_true yes
    change Nat.nth Nat.Prime (baseIndex d i)=t
    rw [←idx,Nat.nth_count prime]

end EmptyBoxes
