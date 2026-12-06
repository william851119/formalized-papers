import AffineStats.LabeledFlats
import AffineStats.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The singleton-flat statistic and its large-dimensional limit (Theorem 1.3). -/

open Filter
open scoped Topology
namespace AffineStats

/-- Maximize the geometric-to-labeled comparison and pass to the ambient limit. -/
theorem lambda_singleton_upper {d : ℕ} (hd : 0 < d) :
    lambda d 1 ≤ (1-(1/2:ℝ)^d)^(2^d-1) := by
  have h := (frameFraction_tendsto d).mul (tendsto_lambdaFinite d 1)
  rw [one_mul] at h
  apply le_of_tendsto h
  filter_upwards with n
  obtain ⟨A,hA⟩ := lambdaFinite_attained n d 1
  rw [← hA]
  exact (frame_flat_comparison A).trans (labeled_singleton_upper hd A)

/-- Theorem 1.3, matching independent random sets with the upper bound on all sets. -/
theorem theorem_one_three {d : ℕ} (hd : 0 < d) :
    lambda d 1 = (1-(1/2:ℝ)^d)^(2^d-1) :=
  le_antisymm (lambda_singleton_upper hd) (lambda_singleton_lower d)

/-- In particular the singleton statistic tends to 1/e as the flat dimension grows. -/
theorem lambda_singleton_tendsto_exp_neg_one :
    Tendsto (fun d => lambda d 1) atTop (𝓝 (Real.exp (-1))) := by
  have hbase : Tendsto (fun n : ℕ => 1 + (-1:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds.div_atTop (g := fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (-1:ℝ)/n) atTop (𝓝 0))
  have ht := (Real.tendsto_one_add_div_pow_exp (-1)).div hbase one_ne_zero
  rw [div_one] at ht
  have hpow : Tendsto (fun d : ℕ => (2:ℕ)^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply (ht.comp hpow).congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [theorem_one_three hd]
  let m : ℕ := 2^d
  let b : ℝ := 1-(1/2:ℝ)^d
  have hm : 0 < m := by positivity
  have hb : b ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega : d≠0))).ne'
  have eq : 1 + (-1:ℝ)/(m:ℝ) = b := by simp [b, m, div_eq_mul_inv, sub_eq_add_neg]
  change ((1+(-1:ℝ)/m)^m)/(1+(-1:ℝ)/m) = b^(m-1)
  rw [eq, div_eq_iff hb, ← pow_succ, Nat.sub_one_add_one_eq_of_pos hm]

end AffineStats
