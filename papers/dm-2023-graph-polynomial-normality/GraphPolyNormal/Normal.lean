import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace GraphPolyNormal
open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped Topology
noncomputable section

/-- Normalized weight of the coefficient of degree k. -/
def mass (P : Polynomial ℝ) (k : ℕ) := P.coeff k / P.eval 1

def mean (P : Polynomial ℝ) := ∑ k ∈ P.support, (k : ℝ) * mass P k

def variance (P : Polynomial ℝ) := ∑ k ∈ P.support, ((k : ℝ) - mean P)^2 * mass P k

def coefficientCDF (P : Polynomial ℝ) (y : ℝ) :=
  ∑ k ∈ P.support, if (k : ℝ) ≤ y then mass P k else 0

def standardCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Definition 1.1 in normalized form. Each row uses its coefficient mean
and standard deviation and the comparison is uniform over real thresholds. -/
def Normal (P : ℕ → Polynomial ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < variance (P n)) ∧
  TendstoUniformly (fun n x => coefficientCDF (P n)
    (mean (P n) + x * Real.sqrt (variance (P n)))) standardCDF atTop

end
end GraphPolyNormal
