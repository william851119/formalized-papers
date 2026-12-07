import CliquePowers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CliquePowers

open Finset Set
noncomputable section

/-- The consecutive factors with indices in [a,a+k). -/
def block (a k : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range k, (x - (a + i : ℕ))

def reciprocals (a k : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range k, 1 / (x - (a+i : ℕ))

private theorem factor_pos {a k i : ℕ} {x : ℝ} (hx : (a+k : ℕ) - (1:ℝ) < x)
    (hi : i ∈ range k) : 0 < x - (a+i : ℕ) := by
  have h : a+i+1 ≤ a+k := by grind
  have e : ((a+i : ℕ) : ℝ)+1 ≤ (a+k : ℕ) := by exact_mod_cast h
  linarith

theorem block_pos {a k : ℕ} {x : ℝ} (hx : (a+k : ℕ) - (1:ℝ) < x) : 0 < block a k x :=
  prod_pos fun _ hi => factor_pos hx hi

theorem reciprocal_pos {a k : ℕ} {x : ℝ} (hk : 0 < k) (hx : (a+k : ℕ) - (1:ℝ) < x) :
    0 < reciprocals a k x :=
  sum_pos (fun _ hi => one_div_pos.mpr (factor_pos hx hi)) (nonempty_range_iff.mpr hk.ne')

theorem block_append (a m n : ℕ) (x : ℝ) :
    block a (m+n) x = block a m x * block (a+m) n x := by
  simp [block, prod_range_add, Nat.add_assoc]

theorem block_shift (a k : ℕ) (x : ℝ) : block a k x = falling (x-a) k := by
  apply prod_congr rfl
  intro i _
  push_cast
  ring

theorem hasDerivAt_block (a k : ℕ) {x : ℝ} (hx : (a+k : ℕ) - (1:ℝ) < x) :
    HasDerivAt (block a k) (block a k x * reciprocals a k x) x := by
  induction k with
  | zero =>
    rw [show block a 0 = (fun _ => 1) by funext z; simp [block]]
    simpa [reciprocals] using hasDerivAt_const x (1:ℝ)
  | succ k ih =>
    have hk : ((a+k : ℕ) : ℝ) < x := by push_cast at hx ⊢; linarith
    have hd := (ih (by linarith)).mul ((hasDerivAt_id x).sub_const ((a+k : ℕ) : ℝ))
    rw [show block a (k+1) = block a k * (fun z : ℝ => z - (a+k : ℕ)) by
      funext z; simp [block, prod_range_succ]]
    apply hd.congr_deriv
    simp only [Pi.mul_apply, reciprocals, sum_range_succ, id_eq]
    simp only [mul_add, mul_one, one_div]
    rw [mul_assoc (block a k x) (x - ↑(a+k)) (x - ↑(a+k))⁻¹, mul_inv_cancel₀ (sub_pos.mpr hk).ne']
    ring

/-- The varying part of the hypergraph ratio after common factors are cancelled. -/
def blockRatio (j m n : ℕ) (p x : ℝ) : ℝ :=
  block (j+m) n x * (block j m x) ^ (1-p)

theorem hasDerivAt_blockRatio {j m n : ℕ} {p x : ℝ}
    (hx : (j+m+n : ℕ) - (1:ℝ) < x) :
    HasDerivAt (blockRatio j m n p)
      (blockRatio j m n p x * (reciprocals (j+m) n x - (p-1) * reciprocals j m x)) x := by
  have hm : (j+m : ℕ) - (1:ℝ) < x := by push_cast at hx ⊢; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hpos := block_pos hm
  have h := (hasDerivAt_block (j+m) n hx).mul
    ((hasDerivAt_block j m hm).rpow_const (p:=1-p) (Or.inl hpos.ne'))
  apply h.congr_deriv
  rw [Real.rpow_sub_one hpos.ne' (1-p)]
  unfold blockRatio
  field_simp
  ring

private theorem reciprocal_pair {a b : ℕ} {x y : ℝ} (hab : a < b) (hx : (b:ℝ) < x)
    (hxy : x < y) :
    (1 / (y-b)) * (1 / (x-a)) < (1 / (x-b)) * (1 / (y-a)) := by
  have ha : (a:ℝ) < b := by exact_mod_cast hab
  rw [one_div_mul_one_div, one_div_mul_one_div]
  apply one_div_lt_one_div_of_lt (mul_pos (by linarith) (by linarith))
  nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr ha)]

theorem reciprocal_ratio_anti {j m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    StrictAntiOn (fun x => reciprocals (j+m) n x / reciprocals j m x)
      (Ioi ((j+m+n : ℕ) - (1:ℝ))) := by
  intro x hx y hy hxy
  have hx' : (j+m : ℕ) - (1:ℝ) < x := by
    change (j+m+n : ℕ) - (1:ℝ) < x at hx
    push_cast at hx ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [div_lt_div_iff₀ (reciprocal_pos hm (hx'.trans hxy)) (reciprocal_pos hm hx')]
  unfold reciprocals
  simp only [sum_mul, mul_sum]
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne')
  intro a ha
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
  intro b hb
  exact reciprocal_pair (by grind : j+a < j+m+b) (by linarith [factor_pos hx hb]) hxy

end
end CliquePowers
