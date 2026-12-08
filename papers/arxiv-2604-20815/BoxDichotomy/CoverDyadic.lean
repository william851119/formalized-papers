import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Positivity

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section

/-- A run of complete bins in the sorted point order. -/
def full (lo hi h j : ℕ) : Prop := lo≤j*2^h ∧ (j+1)*2^h≤hi

/-- Use only the maximal dyadic bins contained in a run. -/
def canonical (H lo hi h j : ℕ) : Prop :=
  h≤H ∧ full lo hi h j ∧ (h=H ∨ ¬full lo hi (h+1) (j/2))

theorem child_parent {lo hi h j : ℕ} (big : full lo hi (h+1) (j/2)) : full lo hi h j := by
  obtain ⟨le,ri⟩ := big
  have floor : 2*(j/2)≤j := by omega
  have ceil : j+1≤2*(j/2+1) := by omega
  rw [pow_succ] at le ri
  constructor
  · apply le.trans
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (2^h) floor
  · apply le_trans _ ri
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (2^h) ceil

/-- Every full unit bin belongs to a maximal full dyadic bin. -/
theorem covered {lo hi x : ℕ} (left : lo≤x) (right : x<hi) (H : ℕ) :
    ∃ h≤H, canonical H lo hi h (x/2^h) := by
  let S := (range (H+1)).filter fun h=>full lo hi h (x/2^h)
  have z : 0∈S := by simp [S,full,left,right]
  let h := S.max' ⟨0,z⟩
  have hit := S.max'_mem ⟨0,z⟩
  obtain ⟨room,fits⟩ := mem_filter.mp hit
  have hH : h≤H := by change h∈range (H+1) at room; simpa using room
  refine ⟨h,hH,hH,fits,?_⟩
  by_cases eq : h=H
  · exact Or.inl eq
  · right
    intro parent
    have inside : h+1∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),by
      simpa only [pow_succ,Nat.div_div_eq_div_mul] using parent⟩
    have max : h+1≤h := S.le_max' _ inside
    omega

/-- A full bin with a nonfull parent has its sibling crossing one of the two
endpoints. Thus its index is one of at most two possibilities at a given level. -/
theorem one_of_two {lo hi h j : ℕ} (good : full lo hi h j) (bad : ¬full lo hi (h+1) (j/2)) :
    j=(lo+2^h-1)/2^h ∨ j=hi/2^h-1 := by
  let s := 2^h
  have pos : 0<s := by dsimp [s]; positivity
  change lo≤j*s ∧ (j+1)*s≤hi at good
  rw [full,pow_succ] at bad
  have low : lo≤j*s := good.1
  have top : (j+1)*s≤hi := good.2
  have parent : ¬(lo≤(2*(j/2))*s ∧ (2*(j/2+1))*s≤hi) := by
    simpa only [s,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bad
  by_cases lowFail : lo≤2*(j/2)*s
  · have highFail : hi<2*(j/2+1)*s := lt_of_not_ge (fun h=>parent ⟨lowFail,h⟩)
    have upper : hi<(j+2)*s := highFail.trans_le (Nat.mul_le_mul_right s (by omega))
    have quot : hi/s=j+1 := Nat.div_eq_of_lt_le top upper
    exact Or.inr (by change j=hi/s-1; omega)
  · have lowFail' := lt_of_not_ge lowFail
    have lowBase : (j-1)*s<lo := lt_of_le_of_lt (Nat.mul_le_mul_right s (by omega)) lowFail'
    have upper : lo+s-1<(j+1)*s := by rw [Nat.add_mul,one_mul]; omega
    have base : j*s≤lo+s-1 := by
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.add_one_sub_one] at lowBase
        rw [Nat.add_mul,one_mul]
        omega
    have quot := Nat.div_eq_of_lt_le base upper
    exact Or.inl quot.symm

end
end BoxDichotomy.Cover
