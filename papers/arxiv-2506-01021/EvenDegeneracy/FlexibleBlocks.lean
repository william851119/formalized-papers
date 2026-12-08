import EvenDegeneracy.AsymptoticsSizes
import Mathlib.Data.Nat.Choose.Cast

namespace EvenDegeneracy.Asymptotics
open Filter Real
open scoped Topology
noncomputable section

/-- Proposition 4.3 allows arbitrary balanced blocks as well as the particular
choice in §5.1. At a good prefix the remaining part of the active block has
size at least n/(32s) whenever s is in the indicated finite range. -/
theorem remaining_block_product {n s m N : ℕ} (side : 9*(n:ℝ)/20≤m)
    (used : (N:ℝ)≤n/3) (many : 10≤s) (few : (s:ℝ)≤n/64) :
    (n:ℝ)/32 ≤ (s:ℝ)*((m/(s+1)-N/s:ℕ):ℝ) := by
  let x := m/(s+1)
  let y := N/s
  have sr : (10:ℝ)≤s := by exact_mod_cast many
  have qNat : m≤(s+1)*x+(s+1) := by
    calc m = (s+1)*x+m%(s+1) := (Nat.div_add_mod m (s+1)).symm
         _ ≤ _ := Nat.add_le_add_left (Nat.mod_lt m (by omega)).le _
  have q : (m:ℝ)≤((s:ℝ)+1)*((x:ℝ)+1) := by rw [mul_add,mul_one]; exact_mod_cast qNat
  have ry : (s:ℝ)*(y:ℝ)≤N := by exact_mod_cast Nat.mul_div_le N s
  have scale : ((s:ℝ)+1)*((x:ℝ)+1)≤(11/10)*(s:ℝ)*((x:ℝ)+1) := by gcongr; linarith
  have cast : (x:ℝ)-(y:ℝ)≤((x-y:ℕ):ℝ) := by
    by_cases h : y≤x
    · rw [Nat.cast_sub h]
    · exact (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))).trans (Nat.cast_nonneg _)
  change _≤(s:ℝ)*((x-y:ℕ):ℝ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cast (Nat.cast_nonneg _))
  linarith

/-- A fixed pair of constants in the Θ assumption yields a single positive
rate controlling both the masked rows and the supply of helpers. -/
def blockRate (c C : ℝ) := min c (1/(32*C))

theorem block_rate_pos {c C : ℝ} (hc : 0<c) (hC : 0<C) : 0<blockRate c C :=
  lt_min hc (by positivity)

theorem balanced_block_rate {b c C : ℝ} {n s m N : ℕ} (hC : 0<C)
    (n1 : 1≤(n:ℝ)) (upper : (s:ℝ)≤C*(n:ℝ)^(1-b))
    (side : 9*(n:ℝ)/20≤m) (used : (N:ℝ)≤n/3) (many : 10≤s) (few : (s:ℝ)≤n/64) :
    blockRate c C*(n:ℝ)^b ≤ ((m/(s+1)-N/s:ℕ):ℝ) := by
  have np : 0<(n:ℝ) := lt_of_lt_of_le zero_lt_one n1
  have sp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hp := rpow_nonneg np.le b
  have su := mul_le_mul_of_nonneg_left upper hp
  rw [←mul_left_comm,complement_power np] at su
  have rate : blockRate c C≤1/(32*C) := min_le_right ..
  apply le_of_mul_le_mul_left _ sp
  apply le_trans _ (remaining_block_product side used many few)
  calc
    (s:ℝ)*(blockRate c C*(n:ℝ)^b) ≤ (1/(32*C))*((n:ℝ)^b*s) := by
      rw [mul_left_comm,mul_comm (s:ℝ)]; gcongr
    _ ≤ (1/(32*C))*(C*n) := mul_le_mul_of_nonneg_left su (by positivity)
    _ = _ := by field_simp

theorem flexible_grid {b c C : ℝ} {n s m R : ℕ} (hb : b≤1/2) (hc : 0<c) (hC : 0<C)
    (n1 : 1≤(n:ℝ)) (lower : c*(n:ℝ)^(1-b)≤s) (upper : (s:ℝ)≤C*(n:ℝ)^(1-b))
    (side : 9*(n:ℝ)/20≤m) (many : 10≤s) (few : (s:ℝ)≤n/64) (reserve : m/(s+1)≤R)
    (enough : 3≤blockRate c C*(n:ℝ)^b) :
    blockRate c C*(n:ℝ)^b ≤ ((min (min s R) (R.choose 2):ℕ):ℝ) := by
  have rst := balanced_block_rate (c:=c) hC n1 upper side (N:=0) (by simp; positivity) many few
  simp only [Nat.zero_div,Nat.sub_zero] at rst
  have rb := rst.trans (show ((m/(s+1):ℕ):ℝ)≤R by exact_mod_cast reserve)
  have three : 3≤(R:ℝ) := enough.trans rb
  have pairs : (R:ℝ)≤R.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr three) (Nat.cast_nonneg (α:=ℝ) R)]
  have sb : blockRate c C*(n:ℝ)^b≤s := calc
    _ ≤ c*(n:ℝ)^b := mul_le_mul_of_nonneg_right (min_le_left ..) (rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ c*(n:ℝ)^(1-b) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le n1 (by linarith)) hc.le
    _ ≤ _ := lower
  push_cast
  exact le_min (le_min sb rb) (rb.trans pairs)

/-- The full-prefix width in Proposition 4.3 can accommodate arbitrary
o(n) imbalances between U and W. This includes both terminal vertex counts. -/
theorem flexible_window {a u w n N : ℕ} (total : n=a+u+w) (deleted : N≤w) {t : ℝ}
    (tail : |(N:ℝ)-((a:ℝ)+u)/2|≤t+(a:ℝ)/2) :
    |(N:ℝ)-n/4|≤t+(a:ℝ)+|(w:ℝ)-n/2| ∧
      |((w-N:ℕ):ℝ)-n/4|≤t+(a:ℝ)+2*|(w:ℝ)-n/2| := by
  have eq : (n:ℝ)=a+u+w := by exact_mod_cast total
  have lo := (abs_le.mp tail).1
  have hi := (abs_le.mp tail).2
  have bounds := abs_le.mp (le_refl |(w:ℝ)-n/2|)
  rw [Nat.cast_sub deleted]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [bounds.1,bounds.2,Nat.cast_nonneg (α:=ℝ) a]

end
end EvenDegeneracy.Asymptotics
