import AffineStats.Grassmann
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic

/-! The limit of the finite restriction-rank probability in §2.1. -/

open Filter Finset
open scoped Topology
namespace AffineStats

private noncomputable def block (t : ℝ) (a : ℕ) : ℝ := ∏ r ∈ Ioc 0 a, (1 - t * (1/2 : ℝ)^r)

private theorem prod_reverse (a : ℕ) (f : ℕ → ℝ) :
    (∏ i : Fin a, f (a-i.val)) = ∏ r ∈ Ioc 0 a, f r := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.prod_univ_succ, Finset.prod_Ioc_succ_top (Nat.zero_le a)]
    simpa [Nat.succ_sub_succ_eq_sub, mul_comm] using congrArg (fun b => f (a+1)*b) ih

private theorem block_pos (a : ℕ) {t : ℝ} (ht : t ≤ 1) : 0 < block t a := by
  apply Finset.prod_pos
  intro r hr
  have h := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    (Finset.mem_Ioc.mp hr).1.ne'
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/2:ℝ)^r)]

private theorem gaussian_factor (m r : ℕ) (hr : 0 < r) :
    ((2:ℝ)^(m+r)-1) / (2^r-1) =
      2^m * ((1 - (1/2:ℝ)^m * (1/2:ℝ)^r) / (1 - 1*(1/2:ℝ)^r)) := by
  have hr' : (1:ℝ) < 2^r := one_lt_pow₀ (by norm_num) hr.ne'
  rw [pow_add]
  simp only [div_pow, one_pow, one_mul]
  field_simp

private theorem gaussian_normalized (m a : ℕ) :
    gaussian (m+a) a = (2:ℝ)^(m*a) * block ((1/2:ℝ)^m) a / block 1 a := by
  unfold gaussian block
  have step (i : Fin a) : m + a - i.val = m + (a - i.val) := by omega
  simp_rw [step, gaussian_factor m _ (Nat.sub_pos_of_lt (Fin.isLt _))]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    prod_reverse a (fun r => 1 - (1/2:ℝ)^m * (1/2:ℝ)^r),
    prod_reverse a (fun r => 1 - 1 * (1/2:ℝ)^r)]
  simp [pow_mul, mul_div_assoc]

private theorem block_tendsto (a : ℕ) :
    Tendsto (fun m : ℕ => block ((1/2:ℝ)^m) a) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : Continuous (fun t : ℝ => block t a) := by unfold block; fun_prop
  simpa [Function.comp_def, block] using (hc.continuousAt (x := 0)).tendsto.comp h

/-- With n = m+d, the rank probability tends to the exact finite product in the paper. -/
theorem rank_probability_tendsto {k d : ℕ} (hkd : k ≤ d) :
    Tendsto (fun m : ℕ => (2:ℝ)^((d-k)*m) * gaussian (m+k) k / gaussian (m+d) d)
      atTop (𝓝 (∏ i ∈ Ioc k d, (1-(1/2:ℝ)^i))) := by
  have hb (a : ℕ) : block 1 a ≠ 0 := (block_pos a le_rfl).ne'
  have ht (m : ℕ) (a : ℕ) : block ((1/2:ℝ)^m) a ≠ 0 :=
    (block_pos a (pow_le_one₀ (by norm_num) (by norm_num))).ne'
  have comb (m : ℕ) : (2:ℝ)^((d-k)*m) * 2^(m*k) = 2^(m*d) := by
    rw [← pow_add, Nat.mul_comm (d-k), ← Nat.mul_add, Nat.sub_add_cancel hkd]
  have eq (m : ℕ) : (2:ℝ)^((d-k)*m) * gaussian (m+k) k / gaussian (m+d) d =
      (block ((1/2:ℝ)^m) k / block ((1/2:ℝ)^m) d) * (block 1 d / block 1 k) := by
    rw [gaussian_normalized, gaussian_normalized]
    field_simp [hb, ht]
    rw [comb m, mul_comm ((2:ℝ)^(m*d))]
  simp_rw [eq]
  have h := ((block_tendsto k).div (block_tendsto d) one_ne_zero).mul_const (block 1 d / block 1 k)
  have hsplit : block 1 d / block 1 k = ∏ i ∈ Ioc k d, (1-(1/2:ℝ)^i) := by
    apply (div_eq_iff (hb k)).mpr
    simpa [block, mul_comm] using
      (Finset.prod_Ioc_consecutive (fun i => 1-(1/2:ℝ)^i) (Nat.zero_le k) hkd).symm
  simpa [hsplit] using h

end AffineStats
