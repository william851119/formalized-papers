import CliquePowers.ScalarBlocks

namespace CliquePowers
open Finset

theorem profile_gap {x : ℕ → ℝ} {t : ℕ}
    (step : ∀ i, i+1<t → x (i+1)+1 ≤ x i) {a b : ℕ} (hab : a≤b) (hb : b<t) :
    x b + b ≤ x a + a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have prev := ih (by omega)
    have next := step b hb
    push_cast
    linarith

theorem profileBlock_div (x : ℕ → ℝ) (u : ℝ) (s k : ℕ) :
    profileBlock (fun i => x i / (u-i)) s k = profileBlock x s k / block s k u := by
  simp only [profileBlock, block, prod_div_distrib]

/-- The scalar implication in Appendix A, (8). Its specialization j=m=1 is
Claim 1 in Section 3. Normalize each factor by the corresponding factor at u. -/
theorem block_comparison (x : ℕ → ℝ) (j m n : ℕ) {p u : ℝ} (hm : 0<m) (hp : 0<p)
    (expo : (m:ℝ)*(p-1)≤n) (hu : (j+m+n : ℕ)-(1:ℝ)<u)
    (pos : ∀ i, i<j+m+n → 0<x i) (step : ∀ i, i+1<j+m+n → x (i+1)+1≤x i)
    (full : block 0 (j+m+n) u < profileBlock x 0 (j+m+n)) :
    block 0 j u * (block j m u)^p < profileBlock x 0 j * (profileBlock x j m)^p := by
  let q (i : ℕ) := x i / (u-i)
  have den (i : ℕ) (hi : i<j+m+n) : 0<u-i := by
    have h : (i:ℝ)+1≤(j+m+n : ℕ) := by exact_mod_cast hi
    linarith
  have before (a b : ℕ) (hab : a≤b) (hb : b<j+m+n) (big : 1<q b) : 1≤q a := by
    have := profile_gap step hab hb
    have high := (lt_div_iff₀ (den b hb)).mp big
    apply (le_div_iff₀ (den a (by omega))).mpr
    linarith
  have after (a b : ℕ) (hab : a≤b) (hb : b<j+m+n) (low : q a≤1) : q b≤q a := by
    have hgap := profile_gap step hab hb
    have ha := den a (by omega)
    have small := (div_le_iff₀ ha).mp low
    have hab' : (a:ℝ)≤b := by exact_mod_cast hab
    apply (div_le_div_iff₀ (den b hb) ha).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hab') (show 0≤u-a-x a by linarith),
      mul_nonneg (show 0≤x a+a-(x b+b) by linarith) ha.le]
  have den0 : 0<block 0 (j+m+n) u := block_pos (by simpa using hu)
  have full' : 1<profileBlock q 0 (j+m+n) := by
    rw [show profileBlock q 0 (j+m+n) = _ from profileBlock_div x u 0 (j+m+n)]
    exact (one_lt_div den0).mpr full
  have bound := weighted_blocks_gt_one q j m n hm hp
    (fun i hi => div_pos (pos i hi) (den i hi)) expo before after full'
  have pA : 0<block 0 j u := prod_pos fun i hi => den (0+i) (by have := mem_range.mp hi; omega)
  have pB : 0<block j m u := prod_pos fun i hi => den (j+i) (by have := mem_range.mp hi; omega)
  have px : 0<profileBlock x j m := prod_pos fun i hi => pos (j+i) (by have := mem_range.mp hi; omega)
  change 1 < profileBlock (fun i => x i/(u-i)) 0 j * (profileBlock (fun i => x i/(u-i)) j m)^p at bound
  rw [profileBlock_div,profileBlock_div,Real.div_rpow px.le pB.le,div_mul_div_comm] at bound
  exact (one_lt_div (mul_pos pA (Real.rpow_pos_of_pos pB p))).mp bound

end CliquePowers
