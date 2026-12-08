import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : Finset (Finset V))

/-- Definition 6.1. Copies of a variety have distinct vertex labels. -/
def packings : Finset (Finset G) :=
  univ.filter fun M => (M : Set G).Pairwise fun e f => Disjoint e.val f.val

def packingNumber : ℕ := (packings G).sup card

/-- The probability of seeing the vertex v in an edge drawn from μ. -/
def marginal (μ : G → ℝ) (v : V) : ℝ := ∑ e : G,if v∈e.val then μ e else 0

omit [Fintype V] in
theorem marginal_nonneg {μ : G → ℝ} (prob : μ∈stdSimplex ℝ G) (v : V) : 0≤marginal G μ v :=
  sum_nonneg fun e _ => by split <;> simp [prob.1 e]

/-- Definition 6.4 written with natural logarithms. The continuous extension
of -t log t at zero incorporates the paper's zero-mass convention. -/
def value (s : ℕ) (μ : G → ℝ) : ℝ := exp ((∑ v,negMulLog (marginal G μ v))/s)

theorem value_product (s : ℕ) {μ : G → ℝ} (prob : μ∈stdSimplex ℝ G) :
    value G s μ = ∏ v, (marginal G μ v) ^ (-(marginal G μ v)/(s:ℝ)) := by
  unfold value
  rw [div_eq_mul_inv,sum_mul,Real.exp_sum]
  apply prod_congr rfl
  intro v _
  rcases (marginal_nonneg G prob v).eq_or_lt with zero|pos
  · simp [←zero,negMulLog_def]
  · rw [rpow_def_of_pos pos,negMulLog_def]
    congr 1
    ring

theorem continuous_value (s : ℕ) : Continuous (value G s) := by
  apply Real.continuous_exp.comp
  apply Continuous.div_const
  apply continuous_finsetSum
  intro v _
  apply Real.continuous_negMulLog.comp
  apply continuous_finsetSum
  intro e _
  by_cases h : v∈e.val
  · simp only [if_pos h]
    exact continuous_apply e
  · simp only [if_neg h]
    exact continuous_const

theorem exists_optimal [Nonempty G] (s : ℕ) :
    ∃ μ ∈ stdSimplex ℝ G, ∀ η∈stdSimplex ℝ G, value G s η ≤ value G s μ := by
  have live : (stdSimplex ℝ G).Nonempty := ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary G)⟩
  exact (isCompact_stdSimplex ℝ G).exists_isMaxOn live (continuous_value G s).continuousOn

def optimal [Nonempty G] (s : ℕ) := (exists_optimal G s).choose
def entropyMultiplicity [Nonempty G] (s : ℕ) := value G s (optimal G s)

theorem value_le [Nonempty G] (s : ℕ) {μ : G → ℝ} (prob : μ∈stdSimplex ℝ G) :
    value G s μ ≤ entropyMultiplicity G s := (exists_optimal G s).choose_spec.2 μ prob

theorem marginal_total (s : ℕ) (uniform : ∀ e : G,e.val.card=s)
    {μ : G → ℝ} (prob : μ∈stdSimplex ℝ G) : (∑ v,marginal G μ v)=s := by
  simp only [marginal]
  rw [sum_comm]
  simp only [←sum_filter,sum_const,filter_mem_eq_inter,univ_inter,uniform,nsmul_eq_mul,
    ←mul_sum,prob.2,mul_one]

end
end TightJoints.Multiplicity
