import TightJoints.EntropyMultiplicity
import CliquePowers.EntropyBits

namespace TightJoints.Multiplicity
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : Finset (Finset V))

/-- Choose an edge according to μ and then a uniformly random vertex of
that edge. This is the random variety in Proposition 6.5. -/
def vertexLaw (s : ℕ) (positive : 0<s) (uniform : ∀ e : G,e.val.card=s)
    (μ : G→ℝ) (prob : μ∈stdSimplex ℝ G) : Law V where
  mass v := marginal G μ v / s
  nonneg v := div_nonneg (marginal_nonneg G prob v) (Nat.cast_nonneg _)
  total := by
    simp only [div_eq_mul_inv,←sum_mul,marginal_total G s uniform prob]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr positive.ne')

theorem vertex_entropy (s : ℕ) (positive : 0<s) (uniform : ∀ e : G,e.val.card=s)
    (μ : G→ℝ) (prob : μ∈stdSimplex ℝ G) :
    log (value G s μ)/log 2 = bits (vertexLaw G s positive uniform μ prob) - log (s:ℝ)/log 2 := by
  have sn : (s:ℝ)≠0 := Nat.cast_ne_zero.mpr positive.ne'
  have eq : nats (vertexLaw G s positive uniform μ prob) =
      (∑ v,negMulLog (marginal G μ v))/(s:ℝ) + log (s:ℝ) := by
    change (∑ v,term (marginal G μ v/s))=_
    have t (x : ℝ) : term x=negMulLog x := by simp [term,negMulLog_def]
    simp only [t,div_eq_mul_inv,negMulLog_mul,sum_add_distrib,←sum_mul,←mul_sum,
      marginal_total G s uniform prob]
    simp only [negMulLog_def,Real.log_inv]
    field_simp
  rw [bits,eq,value,Real.log_exp]
  ring

end
end TightJoints.Multiplicity
