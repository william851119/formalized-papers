import GraphPolyNormal.Normal
import Mathlib.Tactic.Linarith

namespace GraphPolyNormal
open Finset Filter MeasureTheory ProbabilityTheory Polynomial
open scoped Topology
noncomputable section

theorem continuous_standardCDF : Continuous standardCDF := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal (by norm_num)
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt (cdf μ) x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim,(cdf μ).rightLim_eq]
  have m := (cdf μ).measure_singleton x
  rw [measure_cdf,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero] at m
  exact le_antisymm (Monotone.leftLim_le (monotone_cdf μ) le_rfl) (by linarith)

theorem mass_le_jump (P : Polynomial ℝ) (pos : ∀j,0≤mass P j) (k : ℕ)
    (y : ℝ) (hy : y<k) : mass P k ≤ coefficientCDF P k - coefficientCDF P y := by
  by_cases hk : k∈P.support
  · simp only [coefficientCDF,←sum_sub_distrib]
    have term (j : ℕ) : 0 ≤ (if (j:ℝ)≤k then mass P j else 0) -
        (if (j:ℝ)≤y then mass P j else 0) := by
      by_cases jy : (j:ℝ)≤y
      · simp [jy,jy.trans hy.le]
      · simp [jy]; split <;> simp [pos]
    have bound := single_le_sum (s:=P.support) (fun j _=>term j) hk
    simpa [not_le.mpr hy] using bound
  · have zero : mass P k=0 := by simp [mass,notMem_support_iff.mp hk]
    rw [zero,sub_nonneg]
    apply sum_le_sum
    intro j _
    by_cases jy : (j:ℝ)≤y
    · simp [jy,jy.trans hy.le]
    · simp only [if_neg jy]; split <;> simp [pos]

/-- A coefficient cannot retain a positive share of the row when its
standardized CDF converges uniformly to a continuous distribution. -/
theorem atom_vanishes {P : ℕ→Polynomial ℝ} (normal : Normal P)
    (pos : ∀n k,0≤mass (P n) k) (k : ℕ→ℕ) :
    Tendsto (fun n=>mass (P n) (k n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have ep : 0<ε/4 := by linarith
  filter_upwards [normal.1,Metric.tendstoUniformly_iff.mp normal.2 (ε/4) ep] with n hn close
  let σ := Real.sqrt (variance (P n))
  have sp : 0<σ := Real.sqrt_pos.mpr hn
  let x := ((k n:ℝ)-mean (P n))/σ
  have eq : mean (P n)+x*σ=k n := by dsimp [x]; field_simp; ring
  obtain ⟨δ,dp,cont⟩ := Metric.continuousAt_iff.mp (continuous_standardCDF.continuousAt (x:=x)) (ε/4) ep
  let z := x-δ/2
  have zx : z<x := by dsimp [z]; linarith
  have near : dist z x<δ := by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr zx)]; dsimp [z]; linarith
  have smaller : mean (P n)+z*σ<k n := by rw [←eq]; linarith [mul_lt_mul_of_pos_right zx sp]
  have jump := mass_le_jump (P n) (pos n) (k n) _ smaller
  have cx := close x
  have cz := close z
  have cg := cont near
  change dist (standardCDF x) (coefficientCDF (P n) (mean (P n)+x*σ)) < ε/4 at cx
  change dist (standardCDF z) (coefficientCDF (P n) (mean (P n)+z*σ)) < ε/4 at cz
  rw [eq] at cx
  rw [Real.dist_eq,abs_lt] at cx cz cg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos n _)]
  linarith

end
end GraphPolyNormal
