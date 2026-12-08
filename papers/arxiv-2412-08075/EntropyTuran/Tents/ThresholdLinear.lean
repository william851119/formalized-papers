import EntropyTuran.Tents.ThresholdSum
import Mathlib.Analysis.SpecificLimits.Basic

namespace EntropyTuran.Tents
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The largest positive s at most k satisfying (A.1). -/
def largestFeasible (k r : ℕ) : ℕ :=
  sSup {s : ℕ | 0 < s ∧ s ≤ k ∧ thresholdSum r s ≤ (k : ℝ) - s}

theorem largestFeasible_spec {k r : ℕ} (hk : 0 < k) :
    IsGreatest {s : ℕ | 0 < s ∧ s ≤ k ∧ thresholdSum r s ≤ (k : ℝ) - s}
      (largestFeasible k r) := by
  let S := {s : ℕ | 0 < s ∧ s ≤ k ∧ thresholdSum r s ≤ (k : ℝ) - s}
  have bound : BddAbove S := ⟨k,fun _ h => h.2.1⟩
  have ne : S.Nonempty := ⟨1,by
    refine ⟨by decide,hk,?_⟩
    simp [thresholdSum,show (1:ℝ)≤k by exact_mod_cast hk]⟩
  exact ⟨Nat.sSup_mem ne bound,fun _ h => le_csSup bound h⟩

private theorem threshold_step {r s : ℕ} (hs : 0<s) :
    thresholdSum r (s+1) = thresholdSum r s + (s:ℝ)/((r:ℝ)-s) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp [thresholdSum, sum_range_succ]

/-- At the greatest feasible index the logarithmic approximation has bounded
error, uniformly in k and r. -/
theorem largestFeasible_log {k r : ℕ} (hk : 2≤k) (kr : k≤r) :
    let s := largestFeasible k r
    s < k ∧ |(r:ℝ)*log (((r:ℝ)-1)/(r-s))-k| ≤ 40 := by
  let s := largestFeasible k r
  have spec := largestFeasible_spec (r:=r) (show 0<k by omega)
  obtain ⟨hs,sk,good⟩ := spec.1
  change 0 < s at hs
  change s ≤ k at sk
  change thresholdSum r s ≤ (k:ℝ)-s at good
  obtain ⟨growth,gap,lo,hi⟩ := lemmaA_1 hk hs sk kr good
  have lt : s < k := by
    apply lt_of_le_of_ne sk
    intro eq
    rw [eq,sub_self,mul_zero] at growth
    have kp : 0<(k:ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [growth,sq_pos_of_pos kp]
  have fails : (k:ℝ)-(s+1:ℕ) < thresholdSum r (s+1) := by
    by_contra! yes
    have h := spec.2 (show 0<s+1 ∧ s+1≤k ∧ thresholdSum r (s+1) ≤ (k:ℝ)-(s+1:ℕ)
      from ⟨by omega,lt,yes⟩)
    change s+1≤s at h
    omega
  rw [threshold_step hs,Nat.cast_succ] at fails
  have sr : (s:ℝ) ≤ r := by exact_mod_cast sk.trans kr
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have diff : (0:ℝ) < r-s := by linarith only [rp,gap]
  have a : (s:ℝ)/(r-s) ≤ 16 := (div_le_iff₀ diff).mpr (by linarith only [gap,sr])
  have b : 32*(s:ℝ)/r ≤ 32 := (div_le_iff₀ rp).mpr (by linarith only [sr])
  exact ⟨lt,abs_le.mpr ⟨by linarith only [lo,fails,a],by linarith only [hi,b,good]⟩⟩

/-- Proposition A.2. When r/k tends to C, the greatest feasible s satisfies
s/k → C(1−exp(−1/C)). -/
theorem propositionA_2 (r : ℕ → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (kr : ∀ᶠ k in atTop, k ≤ r k)
    (ratio : Tendsto (fun k : ℕ => (r k : ℝ)/k) atTop (𝓝 C)) :
    Tendsto (fun k : ℕ => (largestFeasible k (r k) : ℝ)/k)
      atTop (𝓝 (C*(1-Real.exp (-C⁻¹)))) := by
  let s (k : ℕ) := largestFeasible k (r k)
  let L (k : ℕ) := log (((r k:ℝ)-1)/(r k-s k))
  have invK : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have bounded : ∀ᶠ k in atTop, |L k-(k:ℝ)/r k| ≤ 40/(k:ℝ) := by
    filter_upwards [kr,eventually_ge_atTop (2:ℕ)] with k h hk
    have kp : (0:ℝ)<k := Nat.cast_pos.mpr (by omega)
    have rp : (0:ℝ)<r k := Nat.cast_pos.mpr (by omega)
    have b := (largestFeasible_log hk h).2
    change |(r k:ℝ)*L k-k| ≤ 40 at b
    calc
      |L k-(k:ℝ)/r k| = |(r k:ℝ)*L k-k| / (r k:ℝ) := by
        rw [←abs_of_pos rp,←abs_div]
        congr 1
        rw [abs_of_pos rp]
        field_simp
      _ ≤ 40/(r k:ℝ) := div_le_div_of_nonneg_right b rp.le
      _ ≤ 40/(k:ℝ) := div_le_div_of_nonneg_left (by norm_num) kp (by exact_mod_cast h)
  have zero : Tendsto (fun k => L k-(k:ℝ)/r k) atTop (𝓝 0) := by
    have lim : Tendsto (fun k : ℕ => 40/(k:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using invK.const_mul 40
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lim.neg) lim
    · exact bounded.mono (fun _ hk => (abs_le.mp hk).1)
    · exact bounded.mono (fun _ hk => (abs_le.mp hk).2)
  have inverse : Tendsto (fun k : ℕ => (k:ℝ)/r k) atTop (𝓝 C⁻¹) := by
    simpa only [inv_div] using ratio.inv₀ (show C≠0 by linarith)
  have logLim : Tendsto L atTop (𝓝 C⁻¹) := by
    simpa using zero.add inverse
  have result := ratio.sub ((ratio.sub invK).mul (Real.continuous_exp.continuousAt.tendsto.comp logLim.neg))
  apply (show Tendsto (fun k : ℕ => (r k:ℝ)/k-((r k:ℝ)/k-1/k)*exp (-L k))
    atTop (𝓝 (C*(1-exp (-C⁻¹)))) by simpa only [Function.comp_apply,sub_zero,mul_sub,mul_one] using result).congr'
  filter_upwards [kr,eventually_ge_atTop (2:ℕ)] with k h hk
  have lt := (largestFeasible_log hk h).1
  have sk : s k < r k := lt_of_lt_of_le lt h
  have rp : 0 < (r k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<r k by omega))
  have sp : 0 < (r k:ℝ)-s k := sub_pos.mpr (by exact_mod_cast sk)
  have kp : (k:ℝ)≠0 := (Nat.cast_pos.mpr (show 0<k by omega)).ne'
  change _ = (s k:ℝ)/k
  rw [show exp (-L k) = ((r k:ℝ)-s k)/((r k:ℝ)-1) by
    dsimp only [L]
    rw [exp_neg,exp_log (div_pos rp sp),inv_div]]
  field_simp
  ring

end
end EntropyTuran.Tents
