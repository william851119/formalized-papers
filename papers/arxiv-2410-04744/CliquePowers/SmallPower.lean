import CliquePowers.BlockComparison

namespace CliquePowers
open Finset

/-- Each effective size dominates that at the smallest possible complete clique. -/
theorem profile_minimum {x : ℕ → ℝ} {t : ℕ}
    (one : ∀ i, i<t → 1≤x i) (step : ∀ i, i+1<t → x (i+1)+1≤x i)
    {i : ℕ} (hi : i<t) : (t:ℝ)-i≤x i := by
  have h := profile_gap step (show i≤t-1 by omega) (show t-1<t by omega)
  have last := one (t-1) (by omega)
  rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_one] at h
  linarith

/-- A nonempty clique with the indicated entropy budget forces t ≤ u. -/
theorem threshold_ge_clique_size (x : ℕ → ℝ) {j m t : ℕ} {p u : ℝ}
    (hj : 0<j) (hr : j+m≤t) (hp : 0<p) (hu : (j+m : ℕ)-(1:ℝ)<u)
    (one : ∀ i, i<t → 1≤x i) (step : ∀ i, i+1<t → x (i+1)+1≤x i)
    (cap : profileBlock x 0 j * (profileBlock x j m)^p ≤ block 0 j u * (block j m u)^p) :
    (t:ℝ)≤u := by
  by_contra! small
  have den (i : ℕ) (hi : i<j+m) : 0<u-i := by
    have h : (i:ℝ)+1≤(j+m : ℕ) := by exact_mod_cast hi
    linarith
  have lt (i : ℕ) (hi : i<j+m) : u-i<x i :=
    (sub_lt_sub_right small _).trans_le (profile_minimum one step (by omega))
  have a : block 0 j u < profileBlock x 0 j := by
    apply prod_lt_prod (fun i hi => den (0+i) (by have := mem_range.mp hi; omega))
      (fun i hi => (lt (0+i) (by have := mem_range.mp hi; omega)).le)
    exact ⟨0,mem_range.mpr hj,lt (0+0) (by omega)⟩
  have b : block j m u ≤ profileBlock x j m :=
    prod_le_prod (fun i hi => (den (j+i) (by have := mem_range.mp hi; omega)).le)
      fun i hi => (lt (j+i) (by have := mem_range.mp hi; omega)).le
  have bp := block_pos hu
  have ax : 0≤profileBlock x 0 j := prod_nonneg fun i hi =>
    (zero_le_one.trans (one (0+i) (by have := mem_range.mp hi; omega)))
  exact cap.not_gt (mul_lt_mul_of_pos_right a (Real.rpow_pos_of_pos bp p) |>.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le b hp.le) ax))

/-- The contrapositive from Section 3 and Appendix A.1, including the small-budget case. -/
theorem entropy_clique_bound (x : ℕ → ℝ) {j m n K : ℕ} {p u : ℝ}
    (hj : 0<j) (hm : 0<m) (hp : 0<p) (hu : (j+m : ℕ)-(1:ℝ)<u)
    (expo : (m:ℝ)*(p-1)≤n)
    (one : ∀ i, i<j+m+n → 1≤x i) (step : ∀ i, i+1<j+m+n → x (i+1)+1≤x i)
    (count : profileBlock x 0 (j+m+n) = ((j+m+n).factorial:ℝ)*K)
    (cap : profileBlock x 0 j * (profileBlock x j m)^p ≤ block 0 j u * (block j m u)^p) :
    (K:ℝ)≤max (realChoose u (j+m+n)) 0 := by
  have large := threshold_ge_clique_size x hj (Nat.le_add_right _ _) hp hu one step cap
  apply le_trans _ (le_max_left _ _)
  apply (le_div_iff₀ (show 0<((j+m+n).factorial:ℝ) by positivity)).mpr
  by_contra! bad
  have full : block 0 (j+m+n) u < profileBlock x 0 (j+m+n) := by
    rw [block_shift, Nat.cast_zero, sub_zero, count, mul_comm]
    exact bad
  exact cap.not_gt (block_comparison x j m n hm hp expo (by linarith)
    (fun i hi => zero_lt_one.trans_le (one i hi)) step full)

/-- Section 3, Claim 1, including its stated endpoint p=0. -/
theorem claim1 (x : ℕ → ℝ) {t : ℕ} {p u : ℝ} (ht : 3≤t) (hu : (t:ℝ)-1<u)
    (hp : 0≤p) (pt : p≤(t:ℝ)-1) (pos : ∀ i, i<t → 0<x i)
    (step : ∀ i, i+1<t → x (i+1)+1≤x i)
    (full : falling u t < profileBlock x 0 t) : u*(u-1)^p < x 0*(x 1)^p := by
  rcases hp.eq_or_lt with rfl|hp
  · simp only [Real.rpow_zero,mul_one]
    by_contra! h
    exact full.not_ge (prod_le_prod (fun i hi => (pos (0+i) (by simpa using mem_range.mp hi)).le)
      fun i hi => by
        have gap := profile_gap step (Nat.zero_le i) (mem_range.mp hi)
        simp only [zero_add,Nat.cast_zero,add_zero] at gap ⊢
        linarith)
  · have ht' : 1+1+(t-2)=t := by omega
    have hc : ((t-2:ℕ):ℝ)=(t:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2≤t)]; norm_num
    have bound := block_comparison x 1 1 (t-2) (u:=u) (p:=p) (by decide) hp
      (by rw [hc]; norm_num; linarith) (by simpa only [ht'] using hu)
      (by simpa only [ht'] using pos) (by simpa only [ht'] using step)
      (by simpa only [ht',block_shift,Nat.cast_zero,sub_zero] using full)
    simpa [block,profileBlock] using bound

end CliquePowers
