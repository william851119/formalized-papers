import Kakeya.IndexCounts
import Mathlib.Tactic.Ring

/-! The fiber counts and remainder bound for the high-order constraints. -/

namespace Kakeya
open Finset
open scoped Classical
noncomputable section

private theorem rounded_fiber_eq (q t : ℕ) (hq : 0<q) :
    q*(t-t/q) = (q-1)*t+t%q := by
  apply Nat.add_right_cancel (m := q*(t/q))
  rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.div_le_self ..), Nat.add_assoc,
    Nat.mod_add_div, ← Nat.succ_mul, show (q-1).succ=q by omega]

theorem high_index_remainder (s q r R : ℕ) (hq : 0<q) (hr : 0<r) (hR : r≤R) :
    q*(highIndices s q r R).card =
      (q-1)*(∑ i ∈ boundedExponents s (r-1), i.degree) +
        ∑ i ∈ boundedExponents s (r-1), i.degree%q := by
  rw [high_fibers _ _ _ _ hR hr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => rounded_fiber_eq q i.degree hq

theorem high_index_bounds (s q r R : ℕ) (hq : 0<q) (hr : 0<r) (hR : r≤R) :
    let S := ∑ i ∈ boundedExponents s (r-1), i.degree
    (q-1)*S ≤ q*(highIndices s q r R).card ∧ q*(highIndices s q r R).card ≤
      (q-1)*S+q*(r+s-1).choose s := by
  rw [high_index_remainder _ _ _ _ hq hr hR]
  refine ⟨Nat.le_add_right .., Nat.add_le_add_left ?_ _⟩
  calc
    _ ≤ ∑ _i ∈ boundedExponents s (r-1), q := Finset.sum_le_sum fun i _ => (Nat.mod_lt i.degree hq).le
    _ = _ := by simp [card_boundedExponents, show r-1+s=r+s-1 by omega, Nat.mul_comm]

end
end Kakeya
