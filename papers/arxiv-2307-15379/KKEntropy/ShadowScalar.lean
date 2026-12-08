import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

namespace KKEntropy
open Finset Real

private theorem exp_prefix_product (h : ℕ → ℝ) (h0 : h 0=0) (n : ℕ) :
    ∏ i ∈ range n, exp (h (i+1)-h i) = exp (h n) := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [prod_range_succ,ih,←exp_add]; congr 1; ring

/-- The end of the §4.2 proof. The adjusted conditional sizes decrease,
and comparing their product bounds the final conditional size. -/
theorem shadow_profile_bound (c : ℕ→ℕ) (h : ℕ→ℝ) {d M N : ℕ} {t : ℝ} (hd : 0<d)
    (mpos : 0<M) (npos : 0<N) (mono : ∀ {i j}, i≤j → j<d → c i≤c j)
    (h0 : h 0=0) (hm : h d=Real.log M) (hn : h (d-1)≤Real.log N)
    (step : ∀ k, k+2≤d → exp (h (k+2)-h (k+1)) + ((c (k+1)-c k : ℕ):ℝ) ≤ exp (h (k+1)-h k))
    (ht : (c (d-1):ℝ)≤t) (count : (M:ℝ)=∏ i ∈ range d, (t-c i)) :
    ∏ i ∈ range (d-1), (t-c i) ≤ (N:ℝ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.add_one_sub_one] at *
  let x (i : ℕ) := exp (h (i+1)-h i)
  have prod (k : ℕ) : ∏ i ∈ range k, x i=exp (h k) := exp_prefix_product h h0 k
  have realM : 0<(M:ℝ) := Nat.cast_pos.mpr mpos
  have all : ∏ i ∈ range (l+1), x i=M := by rw [prod,hm,exp_log realM]
  have gt : (c l:ℝ)<t := by
    apply lt_of_le_of_ne ht
    intro eq
    rw [prod_range_succ,←eq,sub_self,mul_zero] at count
    exact realM.ne' count
  have descending {i j : ℕ} (ij : i≤j) (jl : j≤l) : x j+(c j:ℝ)≤x i+(c i:ℝ) := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j jj ih =>
      have next := step j (by omega)
      rw [Nat.cast_sub (mono (Nat.le_succ _) (by omega))] at next
      have prev := ih (by omega)
      change x (j+1) + ((c (j+1):ℝ)-(c j:ℝ))≤x j at next
      linarith
  have last : x l≤t-c l := by
    by_contra! large
    have strict := prod_lt_prod_of_nonempty (s:=range (l+1)) (f:=fun i => t-(c i:ℝ)) (g:=x)
      (fun i hi => by
        have le := mono (show i≤l by simpa using mem_range.mp hi) (Nat.lt_succ_self l)
        exact sub_pos.mpr (lt_of_le_of_lt (Nat.cast_le.mpr le) gt))
      (fun i hi => by
        have dec := descending (i:=i) (j:=l) (by simpa using mem_range.mp hi) le_rfl
        linarith) (by simp)
    linarith [count,all]
  have cap : exp (h l)≤N := (exp_le_exp.mpr hn).trans_eq (exp_log (Nat.cast_pos.mpr npos))
  have middle : (∏ i ∈ range l, (t-c i))*(t-c l) = (∏ i ∈ range l, x i)*x l := by
    rw [←prod_range_succ,←prod_range_succ,all,←count]
  apply le_trans _ cap
  rw [←prod l]
  apply le_of_mul_le_mul_right (a:=t-(c l:ℝ)) _ (sub_pos.mpr gt)
  rw [middle]
  exact mul_le_mul_of_nonneg_left last (by rw [prod]; positivity)

end KKEntropy
