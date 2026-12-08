import GraphPolyNormal.Normal

namespace GraphPolyNormal
open Filter Set Finset ProbabilityTheory Polynomial
open scoped Topology
noncomputable section

private def errorAt (P : ℝ[X]) (x : ℝ) :=
  |coefficientCDF P (mean P+x*Real.sqrt (variance P))-standardCDF x|

/-- Equation (1), using the supremum over the real threshold. -/
def cdfDistance (P : ℝ[X]) := ⨆ x : ℝ,errorAt P x

theorem equation_one {P : ℕ→ℝ[X]} (pos : ∀n k,0≤mass (P n) k)
    (total : ∀n,∑k∈(P n).support,mass (P n) k=1) (vp : ∀ᶠ n in atTop,0<variance (P n)) :
    Normal P ↔ Tendsto (fun n=>cdfDistance (P n)) atTop (𝓝 0) := by
  have bounds (n : ℕ) : BddAbove (range (errorAt (P n))) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    unfold errorAt
    let y := mean (P n)+x*Real.sqrt (variance (P n))
    have low : 0≤coefficientCDF (P n) y := sum_nonneg (fun k _=>by split <;> simp [pos])
    have high : coefficientCDF (P n) y≤1 := (sum_le_sum (g:=mass (P n)) (fun k _=>by split <;> simp [pos])).trans_eq (total n)
    apply abs_le.mpr
    change -1 ≤ coefficientCDF (P n) y-standardCDF x ∧ coefficientCDF (P n) y-standardCDF x≤1
    constructor <;> linarith [show 0≤standardCDF x from cdf_nonneg _ _,show standardCDF x≤1 from cdf_le_one _ _]
  have nonneg (n) : 0≤cdfDistance (P n) := (abs_nonneg _).trans (le_ciSup (bounds n) 0)
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [Metric.tendstoUniformly_iff.mp h.2 (ε/2) (by linarith)] with n each
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg n)]
    apply lt_of_le_of_lt _ (half_lt_self ep)
    apply ciSup_le
    intro x
    simpa only [errorAt,Real.dist_eq,abs_sub_comm] using (each x).le
  · intro h
    refine ⟨vp,Metric.tendstoUniformly_iff.mpr ?_⟩
    intro ε ep
    filter_upwards [Metric.tendsto_nhds.mp h ε ep] with n bound
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg n)] at bound
    intro x
    rw [Real.dist_eq,abs_sub_comm]
    exact (le_ciSup (bounds n) x).trans_lt bound

end
end GraphPolyNormal
