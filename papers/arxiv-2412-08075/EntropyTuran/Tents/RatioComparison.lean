import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EntropyTuran.Tents
open Finset Real
open scoped BigOperators

/-- If each new term dominates the mean of the preceding terms, giving
later terms more weight can only increase the mean. This is the
telescoping step with the averages of zⱼ/(zₖ−zⱼ) in Lemma 7.5. -/
private theorem weighted_prefix (n : ℕ) (u c : ℕ → ℝ)
    (inc : ∀ i j, i < j → j < n → c i ≤ c j)
    (prefix_le : ∀ i < n, (∑ j ∈ range i, u j) ≤ i*u i) :
    (∑ j ∈ range n, c j)*(∑ j ∈ range n, u j) ≤ n*(∑ j ∈ range n, c j*u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    let C := ∑ j ∈ range n, c j
    let U := ∑ j ∈ range n, u j
    let W := ∑ j ∈ range n, c j*u j
    have old : C*U ≤ n*W := ih (fun i j h hj => inc i j h (by omega))
      (fun i hi => prefix_le i (by omega))
    have hC : C ≤ n*c n := by
      have h := sum_le_sum (fun j (hj : j ∈ range n) => inc j n (mem_range.mp hj) n.lt_succ_self)
      simpa [C] using h
    have hU : U ≤ n*u n := prefix_le n n.lt_succ_self
    simp only [sum_range_succ,Nat.cast_add_one]
    change (C+c n)*(U+u n) ≤ ((n:ℝ)+1)*(W+c n*u n)
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hU),
      mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (sub_nonneg.mpr old)]

/-- Weighted AM-GM in logarithmic form. -/
private theorem weighted_log {w a b t : ℝ} (hw : 0 ≤ w) (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (eq : w*a+b=(1+w)*t) : w*log a+log b ≤ (1+w)*log t := by
  have A := log_le_sub_one_of_pos (div_pos ha ht)
  have B := log_le_sub_one_of_pos (div_pos hb ht)
  rw [log_div ha.ne' ht.ne'] at A
  rw [log_div hb.ne' ht.ne'] at B
  have cancel : w*(a/t-1)+(b/t-1)=0 := by field_simp; linarith
  linarith only [mul_le_mul_of_nonneg_left A hw,B,cancel]

private theorem comparison_step (n : ℕ) (u c v : ℕ → ℝ) (t : ℝ)
    (c0 : ∀ i < n, 0 ≤ c i) (inc : ∀ i j, i < j → j < n → c i ≤ c j)
    (earlier : ∀ i < n, (∑ j ∈ range i, u j) ≤ i*u i)
    (ratio : (∑ j ∈ range n, u j) ≤ ∑ j ∈ range n, v j)
    (point : ∀ j < n, c j*u j+v j ≤ (1+c j)*t) :
    (∑ j ∈ range n, u j) ≤ n*t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have sum := sum_le_sum (fun j (hj : j ∈ range n) => point j (mem_range.mp hj))
  simp only [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at sum
  have C0 := sum_nonneg (fun j (hj : j ∈ range n) => c0 j (mem_range.mp hj))
  have h := weighted_prefix n u c inc earlier
  set C := ∑ j ∈ range n, c j
  set U := ∑ j ∈ range n, u j
  set W := ∑ j ∈ range n, c j*u j
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<n+C by linarith)).mp
  nlinarith only [h,mul_le_mul_of_nonneg_left (show W+U ≤ ((n:ℝ)+C)*t by linarith) np.le]

/-- Lemma 7.5 in the log domain, with the last coordinate indexed n. -/
private theorem log_comparison (n : ℕ) (y z : ℕ → ℝ)
    (yp : ∀ i ≤ n, 0 < y i) (zp : ∀ i ≤ n, 0 < z i)
    (yi : ∀ i j, i < j → j ≤ n → y i < y j)
    (zi : ∀ i j, i < j → j ≤ n → z i < z j)
    (hyp : ∀ i ≤ n, (∏ j ∈ range i, y j/(y i-y j)) ≤ ∏ j ∈ range i, z j/(z i-z j)) :
    (∑ j ∈ range n, log (y j/z j)) ≤ n*log (y n/z n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let w (j : ℕ) := z j/(z n-z j)
    let v (j : ℕ) := log ((y n-y j)/(z n-z j))
    have dy (j) (hj : j<n) := sub_pos.mpr (yi j n hj le_rfl)
    have dz (j) (hj : j<n) := sub_pos.mpr (zi j n hj le_rfl)
    apply comparison_step n (fun j => log (y j/z j)) w v
    · exact fun j hj => (div_pos (zp _ hj.le) (dz _ hj)).le
    · intro i j ij jn
      apply (div_le_div_iff₀ (dz _ (ij.trans jn)) (dz _ jn)).mpr
      nlinarith only [mul_nonneg (zp n le_rfl).le (sub_nonneg.mpr (zi i j ij jn.le).le)]
    · intro i hi
      exact ih i hi (fun j hj => yp j (hj.trans hi.le)) (fun j hj => zp j (hj.trans hi.le))
        (fun a b ab hb => yi a b ab (hb.trans hi.le)) (fun a b ab hb => zi a b ab (hb.trans hi.le))
        (fun j hj => hyp j (hj.trans hi.le))
    · have py (j) (hj : j ∈ range n) := div_pos (yp j (mem_range.mp hj).le) (dy j (mem_range.mp hj))
      have pz (j) (hj : j ∈ range n) := div_pos (zp j (mem_range.mp hj).le) (dz j (mem_range.mp hj))
      have logged := log_le_log (prod_pos py) (hyp n le_rfl)
      rw [log_prod (fun j hj => (py j hj).ne'),log_prod (fun j hj => (pz j hj).ne')] at logged
      have trans (j) (hj : j ∈ range n) :
          log (y j/z j) - v j = log (y j/(y n-y j))-log (z j/(z n-z j)) := by
        dsimp [v]
        simp only [log_div (yp j (mem_range.mp hj).le).ne' (zp j (mem_range.mp hj).le).ne',
          log_div (dy j (mem_range.mp hj)).ne' (dz j (mem_range.mp hj)).ne',
          log_div (yp j (mem_range.mp hj).le).ne' (dy j (mem_range.mp hj)).ne',
          log_div (zp j (mem_range.mp hj).le).ne' (dz j (mem_range.mp hj)).ne']
        ring
      have H := sum_congr rfl trans
      simp only [sum_sub_distrib] at H
      linarith
    · intro j hj
      have tj := div_pos (yp n le_rfl) (zp n le_rfl)
      apply weighted_log (div_nonneg (zp _ hj.le).le (dz _ hj).le)
        (div_pos (yp _ hj.le) (zp _ hj.le)) (div_pos (dy _ hj) (dz _ hj)) tj
      field_simp [(zp j hj.le).ne',(zp n le_rfl).ne',(dz j hj).ne']
      ring

/-- Lemma 7.5. Comparing the ratios at every prefix bounds the product
of the first n terms relative to the final term. The paper uses k=n+1. -/
theorem lemma7_5 (n : ℕ) (y z : ℕ → ℝ)
    (yp : ∀ i ≤ n, 0 < y i) (zp : ∀ i ≤ n, 0 < z i)
    (yi : ∀ i j, i < j → j ≤ n → y i < y j)
    (zi : ∀ i j, i < j → j ≤ n → z i < z j)
    (hyp : ∀ i ≤ n, (∏ j ∈ range i, y j/(y i-y j)) ≤ ∏ j ∈ range i, z j/(z i-z j)) :
    (∏ j ∈ range n, y j) ≤ (∏ j ∈ range n, z j) * (y n/z n)^n := by
  have h := log_comparison n y z yp zp yi zi hyp
  have dy := prod_pos (fun j (hj : j ∈ range n) => yp j (mem_range.mp hj).le)
  have dz := prod_pos (fun j (hj : j ∈ range n) => zp j (mem_range.mp hj).le)
  have t := div_pos (yp n le_rfl) (zp n le_rfl)
  apply (log_le_log_iff dy (mul_pos dz (pow_pos t _))).mp
  rw [log_mul dz.ne' (pow_pos t _).ne', log_pow,
    log_prod (fun j hj => (yp j (mem_range.mp hj).le).ne'),log_prod (fun j hj => (zp j (mem_range.mp hj).le).ne')]
  have changeSum := sum_congr (s₁:=range n) rfl
    (fun j hj => log_div (yp j (mem_range.mp hj).le).ne' (zp j (mem_range.mp hj).le).ne')
  rw [changeSum,sum_sub_distrib] at h
  linarith

end EntropyTuran.Tents
