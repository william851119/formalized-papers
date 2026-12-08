import KKEntropy.Monotone
import KKEntropy.CyclicMatching

namespace KKEntropy.Higher
open Real

/-- Theorem 3.6. The even-dimensional bound follows by adjoining the suspension
vertex to the immediately preceding odd-dimensional construction. -/
theorem theorem3_6 {d : ℕ} (hd : 2≤d) :
    (if Odd d then (2:ℝ)^d/(d+1) else (2:ℝ)^(d-1)/d) ≤ κ d := by
  classical
  by_cases odd : Odd d
  · rw [if_pos odd]
    apply odd_bound d _ odd
    obtain ⟨a,eq⟩ := odd
    omega
  · rw [if_neg odd]
    by_cases eq : d=2
    · subst d
      norm_num [κ_two]
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp odd
      have odd' : Odd (d-1) := by
        exact ⟨a-1,by omega⟩
      have h := (odd_bound (d-1) (by omega : 3≤d-1) odd').trans (proposition3_5 (d := d-1) (by omega))
      rw [show d-1+1=d by omega] at h
      rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one,sub_add_cancel] at h
      exact h

end KKEntropy.Higher
