import BoxDichotomy.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BoxDichotomy.Constraints
open Finset
open scoped Classical
variable {P : Type*} [Fintype P]

/-- Each monomial of the size function loses at least k factors of b
when all but its omitted coordinate are multiplied together. -/
theorem g_contraction (t b k : ℕ) (hb : 0<b) (n m s : P→ℕ)
    (sz : ∀i,m i*b^(s i)≤n i) (survive : ∀j,k≤∑i∈univ.erase j,s i) :
    b^k*g t m≤g t n := by
  unfold g
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  refine sum_le_sum fun j _=>?_
  let T := univ.erase j
  calc b^k*(∏i∈T,m i) ≤ b^(∑i∈T,s i)*(∏i∈T,m i) :=
         Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (survive j))
       _ = ∏i∈T,m i*b^(s i) := by rw [prod_mul_distrib,prod_pow_eq_pow_sum,Nat.mul_comm]
       _ ≤ ∏i∈T,n i := prod_le_prod' (fun i _=>sz i)

/-- A small part gives the required bound using the count of all tuples. -/
theorem small_product (t b : ℕ) (ht : 0<t) (n : P→ℕ) (j : P) (small : n j≤b) :
    (∏i,n i)≤b*g t n := by
  let term (i : P) := ∏k∈univ.erase i,n k
  have one : term j≤∑i,term i := single_le_sum (f:=term) (fun _ _=>Nat.zero_le _) (mem_univ j)
  calc (∏i,n i) = n j*term j := by rw [Nat.mul_comm]; exact (prod_erase_mul _ _ (mem_univ j)).symm
       _ ≤ b*(∑i,term i) := Nat.mul_le_mul small one
       _ ≤ b*g t n := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ht)

end BoxDichotomy.Constraints
