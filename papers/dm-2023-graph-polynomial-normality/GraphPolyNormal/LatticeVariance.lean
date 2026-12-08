import GraphPolyNormal.CoefficientAtom

namespace GraphPolyNormal
open Filter Set Polynomial MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

theorem strict_standardCDF : StrictMono standardCDF := by
  intro x y xy
  let μ := gaussianReal 0 1
  have h := (cdf μ).measure_Ioc x y
  rw [measure_cdf] at h
  have ac := gaussianReal_absolutelyContinuous' 0 (v:=1) (by norm_num)
  change cdf μ x<cdf μ y
  by_contra! le
  have zero : μ (Ioc x y)=0 := h.trans (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr le))
  have v := ac zero
  simp [Real.volume_Ioc,ENNReal.ofReal_eq_zero,not_le.mpr xy] at v

private theorem lattice_point {P : Polynomial ℝ} {x y : ℝ} (xy : x≤y)
    (increase : coefficientCDF P x < coefficientCDF P y) : ∃k : ℕ,x<k ∧ (k:ℝ)≤y := by
  by_contra! none
  have same : coefficientCDF P x=coefficientCDF P y := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases le : (k:ℝ)≤x
    · simp [le,le.trans xy]
    · simp [le,not_le.mpr (none k (lt_of_not_ge le))]
  exact increase.ne same

/-- A standardized lattice law approaching a Gaussian must have growing
variance. Two adjacent short intervals must each contain a support point. -/
theorem variance_diverges {P : ℕ→Polynomial ℝ} (normal : Normal P) :
    Tendsto (fun n=>variance (P n)) atTop atTop := by
  have scale : Tendsto (fun n=>Real.sqrt (variance (P n))) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    let h := 1/(3*(|M|+1))
    have hp : 0<h := by dsimp [h]; positivity
    let gap := min (standardCDF h-standardCDF 0) (standardCDF (2*h)-standardCDF h)
    have gp : 0<gap := lt_min (sub_pos.mpr (strict_standardCDF hp))
      (sub_pos.mpr (strict_standardCDF (by linarith)))
    filter_upwards [normal.1,Metric.tendstoUniformly_iff.mp normal.2 (gap/3) (by linarith)] with n vp near
    let σ := Real.sqrt (variance (P n))
    let μ := mean (P n)
    have sp : 0<σ := Real.sqrt_pos.mpr vp
    have compare (z : ℝ) : |standardCDF z-coefficientCDF (P n) (μ+z*σ)|<gap/3 := near z
    have h₀ := abs_lt.mp (compare 0)
    have h₁ := abs_lt.mp (compare h)
    have h₂ := abs_lt.mp (compare (2*h))
    simp only [zero_mul,add_zero] at h₀
    have diff1 : gap≤standardCDF h-standardCDF 0 := min_le_left ..
    have diff2 : gap≤standardCDF (2*h)-standardCDF h := min_le_right ..
    obtain ⟨j,jl,jr⟩ := lattice_point (P:=P n) (x:=μ) (y:=μ+h*σ)
      (by nlinarith [mul_pos hp sp]) (by linarith)
    obtain ⟨k,kl,kr⟩ := lattice_point (P:=P n) (x:=μ+h*σ) (y:=μ+(2*h)*σ)
      (by nlinarith [mul_pos hp sp]) (by linarith)
    have jk : j<k := by exact_mod_cast jr.trans_lt kl
    have one : (j:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt jk)
    have reach : 1<2*h*σ := by linarith
    have den : 0<3*(|M|+1) := by positivity
    dsimp [h] at reach
    field_simp [den.ne'] at reach
    linarith [le_abs_self M,abs_nonneg M]
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [scale.eventually_ge_atTop (max M 1),normal.1] with n hn vp
  have one := (le_max_right M 1).trans hn
  have large := (le_max_left M 1).trans hn
  nlinarith [Real.sq_sqrt vp.le,mul_nonneg (sub_nonneg.mpr one) (Real.sqrt_nonneg (variance (P n)))]

end
end GraphPolyNormal
