import GraphPolyNormal.UniformCDF
import GraphPolyNormal.CoefficientLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence

namespace GraphPolyNormal
open Filter MeasureTheory ProbabilityTheory Set Polynomial Complex
open scoped Topology
noncomputable section

/-- Characteristic-function convergence implies the uniform coefficient CDF
limit in Definition 1.1. -/
theorem normal_of_characteristics {P : ℕ→Polynomial ℝ} (pos : ∀n k,0≤mass (P n) k)
    (total : ∀n,∑k∈(P n).support,mass (P n) k=1)
    (vp : ∀ᶠ n in atTop,0<variance (P n))
    (converges : ∀t : ℝ,Tendsto (fun n=>charFun (rowMeasure (P n)) t) atTop
      (𝓝 (exp (((-t^2/2):ℝ):ℂ)))) : Normal P := by
  let Q (n : ℕ) := rowLaw (P n) (pos n) (total n)
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
  have weak : Tendsto Q atTop (𝓝 G) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto (fun n=>charFun (rowMeasure (P n)) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))
    rw [charFun_gaussianReal]
    convert converges t using 2
    push_cast
    ring_nf
  let F (n : ℕ) (x : ℝ) : ℝ := cdf (Q n : Measure ℝ) x
  have point (x : ℝ) : Tendsto (fun n=>F n x) atTop (𝓝 (standardCDF x)) := by
    letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
    have boundary : G (frontier (Iic x))=0 := by
      rw [frontier_Iic]
      change ((gaussianReal 0 1) {x}).toNNReal=0
      simp
    have atX := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto weak boundary
    have out := (NNReal.continuous_coe.tendsto _).comp atX
    change Tendsto (fun n=>(Q n : Measure ℝ).real (Iic x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) at out
    simpa only [F,standardCDF,cdf_eq_real] using out
  have uniform := uniform_standardCDF (F:=F) (fun n=>monotone_cdf _)
    (fun n x=>⟨cdf_nonneg _ _,cdf_le_one _ _⟩) point
  refine ⟨vp,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε ep
  filter_upwards [vp,Metric.tendstoUniformly_iff.mp uniform ε ep] with n hn good
  intro x
  have h := good x
  change dist (standardCDF x) (cdf (Q n : Measure ℝ) x)<ε at h
  rw [cdf_eq_real] at h
  simpa only [Q,rowLaw,ProbabilityMeasure.coe_mk,rowCDF _ (pos n) hn] using h

end
end GraphPolyNormal
