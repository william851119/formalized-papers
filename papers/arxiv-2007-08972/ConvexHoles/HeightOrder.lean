import ConvexHoles.BinaryHeight
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConvexHoles
open Finset

private theorem height_mod (w : ℕ → ℝ) (k m x : ℕ) (fit : k≤m) :
    bitHeight w k (x%2^m)=bitHeight w k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bitHeight_succ,bitHeight_succ,ih (by omega),Nat.testBit_mod_two_pow]
    simp [show k<m by omega]

private theorem height_bounds (w : ℕ → ℝ) (pos : ∀ k,0≤w k) (m x : ℕ) :
    0≤bitHeight w m x ∧ bitHeight w m x≤∑ j∈range m,w j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [bitHeight_succ,sum_range_succ]
    cases x.testBit k <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> linarith [pos k,ih.1,ih.2]

theorem bitHeight_strictMono (w : ℕ → ℝ) (super : ∀ k, (∑ j∈range k,w j)<w k) (m : ℕ) :
    StrictMono (fun x : BinaryWord m => bitHeight w m x.val) := by
  have pos (k : ℕ) : 0≤w k := by
    induction k using Nat.strong_induction_on with
    | h k ih => exact (sum_nonneg (fun j hj => ih j (mem_range.mp hj))).trans (super k).le
  induction m with
  | zero =>
    intro a b h
    have eq : a=b := Fin.ext (by have x := a.isLt; have y := b.isLt; norm_num at x y; omega)
    exact False.elim (h.ne eq)
  | succ m ih =>
    intro a b h
    have av := a.isLt.trans_eq (pow_succ 2 m)
    have bv := b.isLt.trans_eq (pow_succ 2 m)
    have hp : 0<2^m := by positivity
    have ad : a.val/2^m<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have bd : b.val/2^m<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have order : a.val/2^m≤b.val/2^m := Nat.div_le_div_right (Fin.le_iff_val_le_val.mp h.le)
    have abit : a.val.testBit m=decide (a.val/2^m=1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt ad]
    have bbit : b.val.testBit m=decide (b.val/2^m=1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt bd]
    change bitHeight w (m+1) a.val<bitHeight w (m+1) b.val
    rw [bitHeight_succ,bitHeight_succ,abit,bbit]
    by_cases eq : a.val/2^m=b.val/2^m
    · rw [eq,add_lt_add_iff_right]
      rw [←height_mod w m m a.val le_rfl,←height_mod w m m b.val le_rfl]
      apply ih (a:=⟨_,Nat.mod_lt _ hp⟩) (b:=⟨_,Nat.mod_lt _ hp⟩)
      have x := Nat.mod_add_div a.val (2^m)
      have y := Nat.mod_add_div b.val (2^m)
      rw [eq] at x
      change a.val%2^m<b.val%2^m
      exact Nat.lt_of_add_lt_add_right (x.trans_lt ((show a.val<b.val from h).trans_eq y.symm))
    · have nonnegative := Nat.zero_le (a.val/2^m)
      have zero : a.val/2^m=0 := by omega
      have one : b.val/2^m=1 := by omega
      simp [zero,one]
      linarith only [(height_bounds w pos m a.val).2,(height_bounds w pos m b.val).1,super m]

end ConvexHoles
