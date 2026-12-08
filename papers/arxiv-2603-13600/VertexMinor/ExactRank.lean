import VertexMinor.RankProduct
import VertexMinor.RankRecurrence

namespace VertexMinor
open Finset Real RankProduct

/-- Remark 2.3. A labelled graph has even binary adjacency rank, and the number
at rank 2b is the stated product (also zero when 2b exceeds n). -/
theorem remark2_3 :
    (∀n b,rankCount n (2*b+1)=0) ∧
    (∀n b,(rankCount n (2*b):ℝ)=
      (∏i∈range b,(2:ℝ)^(2*i)/((2:ℝ)^(2*i+2)-1))*∏i∈range (2*b),((2:ℝ)^(n-i)-1)) :=
  of_recurrence rankCount rankCount_zero rankCount_one (fun _ _=>rankCount_too_large) rankCount_succ

namespace RankProduct

theorem numerator (b : ℕ) : (∏i∈range b,(2:ℝ)^(2*i))=2^(b*(b-1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ,ih,←pow_add]
    congr 1
    cases b <;> simp
    ring

theorem denominator (b : ℕ) : (2:ℝ)^(b*b)≤∏i∈range b,((2:ℝ)^(2*i+2)-1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ,show (b+1)*(b+1)=b*b+(2*b+1) by ring,pow_add]
    apply mul_le_mul ih _ (by positivity) (ih.trans' (by positivity))
    have one : 1≤(2:ℝ)^(2*b+1) := one_le_pow₀ (by norm_num)
    rw [pow_succ (2:ℝ) (2*b+1)]
    linarith

theorem coefficient_scaled (b : ℕ) : coefficient b*(2:ℝ)^b≤1 := by
  have den := denominator b
  have pos : (0:ℝ)<∏i∈range b,((2:ℝ)^(2*i+2)-1) := lt_of_lt_of_le (by positivity) den
  rw [coefficient,prod_div_distrib,div_mul_eq_mul_div,div_le_one pos,numerator,←pow_add]
  convert den using 2
  congr 1
  cases b <;> simp
  ring

theorem falling_scaled (n a : ℕ) (room : a≤n) :
    falling n a*(2:ℝ)^a.choose 2 ≤ 2^(n*a) := by
  induction a with
  | zero => simp [falling]
  | succ a ih =>
    have prev := ih (by omega)
    have nn : 0≤falling n a := prod_nonneg (fun i _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    rw [falling_succ,Nat.choose_succ_succ,Nat.choose_one_right,pow_add,Nat.mul_succ,pow_add]
    have offset : a+(n-a)=n := by omega
    calc
      _ ≤ (falling n a * 2^a.choose 2) * ((2:ℝ)^a * 2^(n-a)) := by
        have sub : (2:ℝ)^(n-a)-1≤2^(n-a) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left sub (mul_nonneg nn
          (mul_nonneg (show 0≤(2:ℝ)^a by positivity) (show 0≤(2:ℝ)^a.choose 2 by positivity)))]
      _ ≤ _ := by rw [←pow_add,offset]; exact mul_le_mul_of_nonneg_right prev (by positivity)

private theorem double_choose (b : ℕ) : (2*b).choose 2+b=2*b*b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2*(b+1)=2*b+1+1 by omega, Nat.choose_succ_succ,Nat.choose_succ_succ (2*b) 1]
    simp only [Nat.choose_one_right]
    nlinarith

/-- The stronger intermediate exponent 2nb−2b² in the proof of Theorem 2.2. -/
theorem rank_even_bound (n b : ℕ) : (rankCount n (2*b):ℝ) ≤
    (2:ℝ)^((n:ℝ)*(2*b)-2*(b:ℝ)^2) := by
  by_cases room : 2*b≤n
  · have c := coefficient_scaled b
    have f := falling_scaled n (2*b) room
    have nn : 0≤falling n (2*b) := prod_nonneg (fun i _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    have h := mul_le_mul c f (mul_nonneg nn (by positivity)) zero_le_one
    have equ : (rankCount n (2*b):ℝ)*(2:ℝ)^(2*b*b)≤2^(n*(2*b)) := by
      rw [remark2_3.2]
      change coefficient b*falling n (2*b)*_≤_
      rw [←double_choose,pow_add]
      simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm] using h
    have p : (0:ℝ)<(2:ℝ)^(2*b*b) := by positivity
    apply (le_div_iff₀ p).mpr equ |>.trans_eq
    rw [←rpow_natCast,←rpow_natCast,←rpow_sub (by norm_num : (0:ℝ)<2)]
    push_cast
    congr 1
    ring
  · rw [rankCount_too_large (by omega : n<2*b),Nat.cast_zero]
    positivity

end RankProduct

/-- Theorem 2.2 with the positive-rank hypothesis. The rank-zero class consists
of the single edgeless graph. -/
theorem theorem2_2 {s a : ℕ} (positive : 0<a) :
    ((rankClass (Fin s) a).card:ℝ)≤(2:ℝ)^((s:ℝ)*a-2) := by
  change (rankCount s a:ℝ)≤_
  rcases Nat.even_or_odd a with ⟨b,eq⟩|⟨b,eq⟩
  · rw [show a=2*b by omega]
    apply (RankProduct.rank_even_bound s b).trans
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have bp : (1:ℝ)≤b := by exact_mod_cast (show 1≤b by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr bp) (by positivity : 0≤(b:ℝ)+1)]
  · rw [show a=2*b+1 by omega,remark2_3.1,Nat.cast_zero]
    positivity

end VertexMinor
