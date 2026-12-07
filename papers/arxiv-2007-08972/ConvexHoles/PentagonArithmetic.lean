import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ConvexHoles

def PentagonRecurrence (F : ℕ→ℕ) : Prop := ∀ t r : ℕ,5≤r → r≤2^t →
  ∃ j k : ℕ,j+k=2^t/r ∧ j*r.choose 5≤F (t+1) ∧ 2*F t+k≤F (t+1)

private theorem five_choose_lower {r : ℕ} (hr : 8≤r) : r^5≤3840*r.choose 5 := by
  have lower := r.pow_sub_le_descFactorial 5
  rw [Nat.descFactorial_eq_factorial_mul_choose] at lower
  norm_num [Nat.factorial] at lower
  calc r^5 ≤ (2*(r+1-5))^5 := Nat.pow_le_pow_left (by omega) _
       _ = 32*(r+1-5)^5 := by ring
       _ ≤ _ := by omega

private theorem sample_density {n r j k w : ℕ} (hr : 0<r) (hn : r≤n) (total : j+k=n/r)
    (jle : j≤w) (kle : k≤w) : 2*n≤8*r*w := by
  have pos : 0<n/r := Nat.div_pos hn hr
  have lb := Nat.lt_mul_div_succ n hr
  have sub : n/r+1≤4*w := by omega
  calc 2*n ≤ 2*(r*(n/r+1)) := by omega
       _ ≤ 2*(r*(4*w)) := by gcongr
       _ = _ := by ring

/-- Uniform normalized gain over a run of dyadic scales with fixed island
size r. Truncation at r⁵ handles the branch with a convex side. -/
theorem pentagon_scale_gain {F : ℕ→ℕ} (rec : PentagonRecurrence F) {r : ℕ} (hr : 8≤r) (t : ℕ) :
    2^t*min (t-r) (r^5)≤30720*r*F t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases start : t<r
    · have : t+1-r=0 := by omega
      simp [this]
    have rt : r≤2^t := le_trans (by omega : r≤t) (Nat.lt_two_pow_self.le)
    obtain ⟨j,k,tot,rich,mix⟩ := rec t r (by omega) rt
    rcases le_total k j with kj|jk
    · have count := sample_density (by omega : 0<r) rt tot le_rfl kj
      have combos := five_choose_lower hr
      calc
        2^(t+1)*min (t+1-r) (r^5) ≤ (8*r*j)*(3840*r.choose 5) := by
          rw [pow_succ,mul_comm (2^t) 2]
          exact Nat.mul_le_mul count ((min_le_right ..).trans combos)
        _ = 30720*r*(j*r.choose 5) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ rich
    · have count := sample_density (by omega : 0<r) rt tot jk le_rfl
      have inc : min (t+1-r) (r^5) ≤ min (t-r) (r^5)+1 := by omega
      have gain : 2*2^t ≤ 30720*r*k := by
        calc 2*2^t ≤ 8*r*k := count
             _ ≤ _ := by gcongr; norm_num
      calc 2^(t+1)*min (t+1-r) (r^5) ≤ 2*2^t*(min (t-r) (r^5)+1) := by
            rw [pow_succ,mul_comm (2^t) 2]
            exact Nat.mul_le_mul_left _ inc
           _ = 2*(2^t*min (t-r) (r^5))+2*2^t := by ring
           _ ≤ 2*(30720*r*F t)+30720*r*k := Nat.add_le_add (Nat.mul_le_mul_left _ ih) gain
           _ = 30720*r*(2*F t+k) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ mix

end ConvexHoles
