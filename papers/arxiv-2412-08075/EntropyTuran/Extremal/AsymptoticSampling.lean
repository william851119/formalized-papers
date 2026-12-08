import EntropyTuran.Extremal.Averages
import EntropyTuran.Extremal.EdgeLower
import Mathlib.Analysis.SpecificLimits.Basic

namespace EntropyTuran.Extremal
open Finset Filter CliquePowers Spectral
open scoped Classical Topology
noncomputable section

/-- The proportion of injective ordered k-tuples in a sample with replacement. -/
def injectiveFraction (k n : ℕ) : ℝ := k.factorial*n.choose k/(n:ℝ)^k

private theorem fraction_eq (k n : ℕ) :
    injectiveFraction k n = (n.descFactorial k:ℝ)/(n:ℝ)^k := by
  simp [injectiveFraction,Nat.descFactorial_eq_factorial_mul_choose]

theorem fraction_nonneg (k n : ℕ) : 0 ≤ injectiveFraction k n := by
  rw [fraction_eq]; positivity

theorem fraction_le_one (k n : ℕ) (pos : 0<n) : injectiveFraction k n ≤ 1 := by
  rw [fraction_eq,div_le_one (pow_pos (Nat.cast_pos.mpr pos) _)]
  exact_mod_cast Nat.descFactorial_le_pow n k

theorem fraction_tends_to_one (k : ℕ) : Tendsto (injectiveFraction k) atTop (𝓝 1) := by
  induction k with
  | zero =>
    have eq : injectiveFraction 0 = fun _ => 1 := by funext n; simp [injectiveFraction]
    rw [eq]
    exact tendsto_const_nhds
  | succ k ih =>
    have loss : Tendsto (fun n : ℕ => (k:ℝ) * (1/(n:ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (k:ℝ)
    have rate := ((tendsto_const_nhds (x:=(1:ℝ))).sub loss).mul ih
    apply (show Tendsto (fun n : ℕ => (1-k*(1/(n:ℝ)))*injectiveFraction k n) atTop (𝓝 1) by
      simpa using rate).congr'
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (1:ℕ)] with n hk hn
    rw [fraction_eq,fraction_eq,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk,pow_succ]
    have hp : (n:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
    field_simp

/-- Number of ordered edge tuples divided by the number of all tuples. -/
def samplingDensity {n : ℕ} (k : ℕ) (A : Finset (Finset (Fin n))) : ℝ := k.factorial*A.card/(n:ℝ)^k

theorem samplingDensity_le_one {k n : ℕ} {A : Finset (Finset (Fin n))} (hu : Uniform A k)
    (hn : 0<n) : samplingDensity k A ≤ 1 := by
  have sub := mem_powerset.mp (show A ∈ ((univ : Finset (Fin n)).powersetCard k).powerset from
    mem_allGraphs.mpr hu)
  have count : A.card ≤ n.choose k := by simpa using card_le_card sub
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count)
    (Nat.cast_nonneg k.factorial : (0:ℝ)≤_)) (pow_nonneg (Nat.cast_nonneg n) _)).trans
      (fraction_le_one k n hn)

theorem expected_samplingDensity {k m n : ℕ} (hn : 0<n) {G : Finset (Finset (Fin n))} (hu : Uniform G k) :
    mean (fun x : Fin m → Fin n => samplingDensity k (pullback G k x)) =
      injectiveFraction k m * samplingDensity k G := by
  let w (_ : Fin n) : ℝ := (n:ℝ)⁻¹
  have hp : (n:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
  have ht : ∑ v,w v = 1 := by simp [w,hp]
  have estimate := expected_pullback hu w ht m
  have polynomialEq : polynomial G k w = samplingDensity k G := by
    rw [unordered_polynomial G hu]
    have each (e) (he : e∈G) : (∏ v∈e,w v) = ((n:ℝ)^k)⁻¹ := by simp [w,hu e he]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
    unfold samplingDensity
    ring
  simp only [w,prod_const,card_univ,Fintype.card_fin,inv_pow,←mul_sum,polynomialEq] at estimate
  simp only [mean,samplingDensity,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←sum_div,←mul_sum]
  unfold injectiveFraction
  calc
    _ = (k.factorial/(m:ℝ)^k)*(((n:ℝ)^m)⁻¹ * ∑ x : Fin m → Fin n, ((pullback G k x).card:ℝ)) := by ring
    _ = _ := by rw [estimate]; unfold samplingDensity; ring

end
end EntropyTuran.Extremal
