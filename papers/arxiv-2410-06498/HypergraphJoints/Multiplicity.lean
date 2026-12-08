import HypergraphJoints.Geometry
import HypergraphJoints.Sampling
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace HypergraphJoints.Pattern
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] {H : Pattern d r} {L : Fin r → Type*}
    [∀ i, Fintype (L i)] (C : Configuration K H P L) {w : H.Edge → ℝ} (hw : H.Covers w)

namespace Configuration

abbrev Witness (p : P) := {T : H.Tuple L // H.Forms L C.flat (C.point p) T}

instance (p : P) : Fintype (C.Witness p) := Fintype.ofFinite _

instance (p : P) : Nonempty (C.Witness p) := by
  obtain ⟨T,hT⟩ := C.joint p
  exact ⟨⟨T,hT⟩⟩

/-- Distribution of the observed flat for the experiment in Definition 1.13,
extended linearly in the tuple probabilities for the compactness argument. -/
def marginal (p : P) (x : C.Witness p → ℝ) (i : Fin r) (l : L i) : ℝ :=
  ∑ z : C.Witness p × H.Class i,
    if (z.1.val ⟨i,z.2⟩ : L i) = l then x z.1 * (H.edgeLaw hw i).mass z.2 else 0

def logValue (p : P) (x : C.Witness p → ℝ) : ℝ :=
  ∑ i, H.subtotal w i * ((∑ l, negMulLog (C.marginal hw p x i l)) - nats (H.edgeLaw hw i))

theorem marginal_law (p : P) (μ : Law (C.Witness p)) (i : Fin r) (l : L i) :
    C.marginal hw p μ.mass i l =
      (push (H.sample hw μ i) (H.observation (fun z : C.Witness p => z.val) i)).mass l := by
  rw [push_mass]
  rfl

theorem logValue_eq (p : P) (μ : Law (C.Witness p)) :
    C.logValue hw p μ.mass = ∑ i, H.subtotal w i *
      (nats (push (H.sample hw μ i) (H.observation (fun z : C.Witness p => z.val) i)) -
        nats (H.edgeLaw hw i)) := by
  simp only [logValue, nats, negMulLog_def, term, marginal_law, neg_mul]

theorem continuous_logValue (p : P) : Continuous (C.logValue hw p) := by
  apply continuous_finsetSum
  intro i _
  apply Continuous.const_mul
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum
  intro l _
  apply continuous_negMulLog.comp
  apply continuous_finsetSum
  intro z _
  by_cases eq : (z.1.val ⟨i,z.2⟩ : L i) = l
  · simp only [eq, if_true]
    exact (continuous_apply z.1).mul_const _
  · simp only [eq, if_false]
    exact continuous_const

theorem exists_optimalLaw (p : P) : ∃ μ : Law (C.Witness p),
    ∀ ν : Law (C.Witness p), C.logValue hw p ν.mass ≤ C.logValue hw p μ.mass := by
  have live : (stdSimplex ℝ (C.Witness p)).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary (C.Witness p))⟩
  obtain ⟨x,hx,h⟩ := (isCompact_stdSimplex ℝ (C.Witness p)).exists_isMaxOn live
    (C.continuous_logValue hw p).continuousOn
  exact ⟨⟨x,hx.1,hx.2⟩, fun ν => h (show ν.mass ∈ stdSimplex ℝ (C.Witness p) from ⟨ν.nonneg,ν.total⟩)⟩

def optimalLaw (p : P) : Law (C.Witness p) := (C.exists_optimalLaw hw p).choose

/-- Definition 1.13. Writing natural entropy and exponentiating with base e yields
the same multiplicity as writing entropy in bits and raising two to that power. -/
def multiplicity (p : P) : ℝ := exp (C.logValue hw p (C.optimalLaw hw p).mass)

theorem multiplicity_pos (p : P) : 0 < C.multiplicity hw p := exp_pos _

theorem log_multiplicity (p : P) :
    log (C.multiplicity hw p) = C.logValue hw p (C.optimalLaw hw p).mass := log_exp _

theorem le_log_multiplicity (p : P) (ν : Law (C.Witness p)) :
    C.logValue hw p ν.mass ≤ log (C.multiplicity hw p) := by
  rw [C.log_multiplicity hw p]
  exact (C.exists_optimalLaw hw p).choose_spec ν

end Configuration
end
end HypergraphJoints.Pattern
