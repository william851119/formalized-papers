import GraphPolyNormal.CoefficientAtom
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace GraphPolyNormal
open Filter Set ProbabilityTheory MeasureTheory
open scoped Topology
noncomputable section

/-- Pointwise convergence of distribution functions to the Gaussian CDF
is uniform. The finite covering is only needed between the two tails. -/
theorem uniform_standardCDF {F : ℕ→ℝ→ℝ} (mono : ∀n,Monotone (F n))
    (bounds : ∀n x,0≤F n x ∧ F n x≤1)
    (point : ∀x,Tendsto (fun n=>F n x) atTop (𝓝 (standardCDF x))) :
    TendstoUniformly F standardCDF atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  let e := ε/4
  have he : 0<e := by dsimp [e]; linarith
  have tailsL := (tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const he
  have tailsR := (tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_lt
    (show 1-e<1 by linarith)
  obtain ⟨L,hl⟩ := tailsL.exists
  obtain ⟨R,hr⟩ := tailsR.exists
  change standardCDF L < e at hl
  change 1-e < standardCDF R at hr
  have smono : Monotone standardCDF := monotone_cdf _
  have delta (x : ℝ) : ∃d>0, ∀y, dist y x≤d → |standardCDF y-standardCDF x|<e := by
    obtain ⟨δ,dp,good⟩ := Metric.continuousAt_iff.mp (continuous_standardCDF.continuousAt (x:=x)) e he
    exact ⟨δ/2,by linarith,fun y h=>good (by linarith)⟩
  choose d dp close using delta
  let U (x : ℝ) := Ioo (x-d x) (x+d x)
  obtain ⟨s,cover⟩ := (isCompact_Icc (a:=L) (b:=R)).elim_finite_subcover U (fun _=>isOpen_Ioo)
    (fun x _=>mem_iUnion.mpr ⟨x,by exact ⟨by linarith [dp x],by linarith [dp x]⟩⟩)
  have atPoint (x : ℝ) := Metric.tendsto_nhds.mp (point x) e he
  have finite : ∀ᶠ n in atTop, ∀x∈s,
      dist (F n (x-d x)) (standardCDF (x-d x))<e ∧
      dist (F n (x+d x)) (standardCDF (x+d x))<e := by
    exact (s.eventually_all).mpr (fun x _=>(atPoint _).and (atPoint _))
  filter_upwards [atPoint L,atPoint R,finite] with n left right localBound
  intro y
  rw [Real.dist_eq,abs_lt] at left right ⊢
  have e4 : ε=4*e := by dsimp [e]; ring
  by_cases low : y≤L
  · have h₁ := smono low
    have h₂ := mono n low
    have h₃ := (bounds n y).1
    have h₄ : 0≤standardCDF y := cdf_nonneg _ _
    constructor <;> linarith
  by_cases high : R≤y
  · have h₁ := smono high
    have h₂ := mono n high
    have h₃ := (bounds n y).2
    have h₄ : standardCDF y≤1 := cdf_le_one _ _
    constructor <;> linarith
  obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp (cover (show y∈Icc L R from ⟨le_of_not_ge low,le_of_not_ge high⟩))
  obtain ⟨left',right'⟩ := localBound x hx
  change x-d x<y ∧ y<x+d x at near
  have nearL := close x (x-d x) (by rw [Real.dist_eq]; simp [abs_of_pos (dp x)])
  have nearR := close x (x+d x) (by rw [Real.dist_eq]; simp [abs_of_pos (dp x)])
  have yl := smono near.1.le
  have yr := smono near.2.le
  have fl := mono n near.1.le
  have fr := mono n near.2.le
  rw [Real.dist_eq,abs_lt] at left' right'
  rw [abs_lt] at nearL nearR
  constructor <;> linarith

end
end GraphPolyNormal
