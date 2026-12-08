import BoxDichotomy.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P S : Type*} [Fintype P] [Fintype S]

/-- In each monomial of the size function at least one of the two specified
parts remains. Its slices are disjoint, and all other factors can be bounded
by their original sizes. -/
theorem slice_size (t : ℕ) (n : P→ℕ) (m : S→P→ℕ) {a b : P} (ab : a≠b)
    (each : ∀ s i,m s i≤n i) (sa : ∑s,m s a≤n a) (sb : ∑s,m s b≤n b) :
    (∑s,g t (m s))≤g t n := by
  classical
  simp only [g,←mul_sum]
  apply Nat.mul_le_mul_left
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  let T := univ.erase i
  obtain ⟨k,hk,total⟩ : ∃ k∈T, (∑s,m s k)≤n k := by
    by_cases eq : a=i
    · exact ⟨b,by simp [T,←eq,ab.symm],sb⟩
    · exact ⟨a,by simp [T,eq],sa⟩
  calc (∑s,∏ j∈T,m s j) = ∑s,(∏j∈T.erase k,m s j)*m s k :=
         sum_congr rfl fun s _=>(prod_erase_mul _ _ hk).symm
       _ ≤ ∑s,(∏j∈T.erase k,n j)*m s k := sum_le_sum (fun s _=>
         Nat.mul_le_mul_right _ (prod_le_prod' fun j _=>each s j))
       _ ≤ (∏j∈T.erase k,n j)*n k := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ total
       _ = _ := prod_erase_mul _ _ hk

end
end BoxDichotomy
