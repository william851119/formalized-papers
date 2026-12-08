import EntropyTuran.Tents.ProductBound
import Mathlib.Data.Nat.Factorial.BigOperators

namespace EntropyTuran.Tents
open Finset Real
open scoped BigOperators

private theorem normalized_amgm (t : ℕ) (v : ℕ → ℝ) (nn : ∀ i, 0≤v i) :
    (∏ i∈range t,v i) ≤ ((∑ i∈range t,v i)/t)^t := by
  induction t with
  | zero => simp
  | succ n ih =>
    let a := (∑ i∈range n,v i)/(n:ℝ)
    have ha : 0≤a := div_nonneg (sum_nonneg (fun i _ => nn i)) (Nat.cast_nonneg _)
    have total : (n:ℝ)*a = ∑ i∈range n,v i := by
      cases n with
      | zero => simp [a]
      | succ n => dsimp [a]; field_simp
    rw [prod_range_succ,sum_range_succ,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right ih (nn n)).trans (by
      simpa only [total] using weighted_step n a (v n) ha (nn n))

/-- Lemma 8.5. Normalize the i-th term by z+i and apply the
inductive arithmetic–geometric mean inequality. -/
theorem lemma8_5 (t : ℕ) {z : ℝ} (hz : 0≤z) (y : ℕ → ℝ) (nn : ∀ i,0≤y i) :
    (∏ j∈range t,y (j+1)) ≤
      ((∑ j∈range t,y (j+1)/(z+(j+1:ℕ)))/t)^t * ∏ j∈range t,(z+(j+1:ℕ)) := by
  let v (j : ℕ) := y (j+1)/(z+(j+1:ℕ))
  have den (j : ℕ) : 0<z+(j+1:ℕ) := by positivity
  have h := normalized_amgm t v (fun j => div_nonneg (nn _) (den _).le)
  have scale := mul_le_mul_of_nonneg_right h (prod_nonneg (s:=range t) (fun j _ => (den j).le))
  rw [←prod_mul_distrib] at scale
  simpa only [v,div_mul_cancel₀ _ (den _).ne'] using scale

private theorem sum_tail_reverse (k s : ℕ) (hs : 0<s) (sk : s≤k) (f : ℕ → ℝ) :
    (∑ i∈range (k-1), f (i+1)) =
      (∑ i∈range (k-s), f (i+1)) + ∑ j∈range (s-1), f (k-(j+1)) := by
  rw [show k-1=(k-s)+(s-1) by omega,sum_range_add]
  congr 1
  rw [←sum_range_reflect (fun i => f (k-s+i+1)) (s-1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

/-- Claim 8.6. Average the gap inequalities over the first k−s indices.
The same average bounds every subsequent increment from below. The sum
condition in Theorem 8.3 then pays for all s−1 terms of the tail. -/
theorem claim8_6 {k r s : ℕ} (hs : 0<s) (sk : s<k) (kr : k≤r)
    (cond : (∑ j∈range (s-1), ((j+1:ℕ):ℝ)/((r:ℝ)-(j+1:ℕ))) ≤ (k-s:ℕ))
    (x : ℕ → ℝ) (gaps : ∀ i j : ℕ, 1 ≤ i → i ≤ k-s → i ≤ j → j < k →
      x i/((r-k+i:ℕ):ℝ) ≤ x (j+1)-x j) :
    (∑ j∈range (k-1), x (j+1)/((r-k+(j+1):ℕ):ℝ)) ≤ ((k-1:ℕ):ℝ)*(x k/r) := by
  let m := k-s
  let y (i : ℕ) := x i/((r-k+i:ℕ):ℝ)
  let u := (∑ j∈range m,y (j+1))/(m:ℝ)
  have mp : 0<m := Nat.sub_pos_of_lt sk
  have mr := (Nat.cast_pos.mpr mp : (0:ℝ)<m)
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr (by omega)
  have total : (m:ℝ)*u = ∑ j∈range m,y (j+1) := by dsimp [u]; field_simp
  have run (i j d : ℕ) (hi : 1 ≤ i) (hm : i ≤ m) (ij : i ≤ j) (endpt : j+d ≤ k) :
      d*y i ≤ x (j+d)-x j := by
    induction d with
    | zero => simp
    | succ d ih =>
      have prior := ih (by omega)
      have step := gaps i (j+d) hi hm (by omega) (by omega)
      change y i ≤ _ at step
      rw [Nat.cast_succ]
      change _ ≤ x (j+d+1)-x j
      linarith
  have each (i) (hi : 1 ≤ i) (hm : i ≤ m) : y i ≤ x k/r := by
    have ik : i≤k := hm.trans (Nat.sub_le ..)
    have h := run i i (k-i) hi hm le_rfl (by omega)
    rw [Nat.add_sub_of_le ik,Nat.cast_sub ik] at h
    have pos : (0:ℝ)<((r-k+i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have mul : y i*((r-k+i:ℕ):ℝ) = x i := div_mul_cancel₀ _ pos.ne'
    rw [Nat.cast_add,Nat.cast_sub kr] at mul
    apply (le_div_iff₀ rp).mpr
    nlinarith only [h,mul]
  have avg : u ≤ x k/r := by
    have h := sum_le_sum (s:=range m) (fun j hj => each (j+1) (by omega) (mem_range.mp hj))
    rw [sum_const,card_range,nsmul_eq_mul,←total] at h
    exact le_of_mul_le_mul_left h mr
  have tail (j) (hj : j∈range (s-1)) :
      y (k-(j+1)) ≤ x k/r + (j+1:ℕ)/((r:ℝ)-(j+1:ℕ))*(x k/r-u) := by
    have jl := mem_range.mp hj
    have jk : j+1≤k := by omega
    have jr : (0:ℝ)<r-(j+1:ℕ) := sub_pos.mpr (by exact_mod_cast (show j+1<r by omega))
    have h := sum_le_sum (s:=range m) (fun b hb => run (b+1) (k-(j+1)) (j+1)
      (by omega) (mem_range.mp hb) (by have := mem_range.mp hb; dsimp [m] at *; omega) (by omega))
    rw [←mul_sum,←total,sum_const,card_range,nsmul_eq_mul,Nat.sub_add_cancel jk] at h
    have inc : ((j+1:ℕ):ℝ)*u ≤ x k-x (k-(j+1)) :=
      le_of_mul_le_mul_left (by nlinarith only [h] : (m:ℝ)*_ ≤ (m:ℝ)*_) mr
    have denominator : ((r-k+(k-(j+1)):ℕ):ℝ) = r-(j+1:ℕ) := by
      rw [Nat.cast_add,Nat.cast_sub kr,Nat.cast_sub jk]; ring
    change x (k-(j+1))/((r-k+(k-(j+1)):ℕ):ℝ) ≤ _
    rw [denominator]
    apply (div_le_iff₀ jr).mpr
    field_simp [rp.ne',jr.ne'] at ⊢
    nlinarith [mul_le_mul_of_nonneg_left inc rp.le]
  have tailSum := sum_le_sum tail
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul] at tailSum
  have cap := mul_le_mul_of_nonneg_right cond (sub_nonneg.mpr avg)
  change (∑ j∈range (k-1), y (j+1)) ≤ _
  rw [sum_tail_reverse k s hs sk.le,←total]
  have split : ((k-1:ℕ):ℝ) = m+(s-1:ℕ) := by
    exact_mod_cast (show k-1=m+(s-1) by dsimp [m]; omega)
  rw [split]
  change _ ≤ (m:ℝ)*_ at cap
  nlinarith only [tailSum,cap]

end EntropyTuran.Tents
