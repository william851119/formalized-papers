import HypergraphJoints.AxisMultiplicity
import HypergraphJoints.GeometricShearer
import KKEntropy.Shearer

namespace HypergraphJoints.Axis.Axes
open CliquePowers.Entropy Finset Real KKEntropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)]
    {Ω : Type*} [Fintype Ω] {w : Fin r → ℝ} (hw : S.pattern.Covers (S.weights w)) (hd : 0 < d)

include hw hd in
/-- Equation (6.3). With one copy of each flat, observing it records exactly the
projected coordinates and the conditional entropy given the point vanishes. -/
theorem equation6_3 (μ : Law Ω) (X : Ω → (j : Fin d) → V j)
    (key : Pattern.KeyInequality (S.grid (V := V) (fun _ _ => 1)) (S.weights w)) :
    nats (push μ X) ≤ (∑ i, w i * restrictedH μ X (S.coords i)) +
        log (S.pattern.jointConstant (S.weights w)) := by
  let f (i : Fin r) (_ : S.Fiber (V := V) i) := 1
  let pt (a : Ω) : S.Supported f := ⟨X a,fun _ => Nat.zero_lt_one⟩
  let label (p : S.Supported f) (i : Fin r) : Fin (f i (S.restrict p.val i)) := 0
  let T (a : Ω) := S.tuple f (pt a) (label (pt a))
  have h := Pattern.geometricShearer_of_allocation (S.grid f) hw hd key μ pt T
    (fun a _ => S.tuple_forms f (pt a) (label (pt a)))
  have hp : nats (push μ pt) = nats (push μ X) := nats_fibers _ _ _ (by
    intro a b; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
  have noCond (i : Fin r) :
      given (S.pattern.sample hw μ i) (S.pattern.observation T i) (fun z => pt z.1) = 0 := by
    unfold given
    apply sub_eq_zero.mpr
    apply nats_fibers
    intro a b
    constructor
    · exact fun eq => congrArg Prod.fst eq
    · intro eq
      apply Prod.ext eq
      exact congrArg (fun p : S.Supported f => (⟨S.restrict p.val i, label p i⟩ : S.Copies f i)) eq
  have projected (i : Fin r) :
      nats (push (S.pattern.sample hw μ i) (S.pattern.observation T i)) =
        restrictedH μ X (S.coords i) := by
    rw [S.one_edge_observation hw]
    apply nats_fibers
    intro a b
    constructor
    · exact fun eq => congrArg Sigma.fst eq
    · intro eq
      change S.restrict (X a) i = S.restrict (X b) i at eq
      exact congrArg (fun u : S.Fiber i => (⟨u,0⟩ : S.Copies f i)) eq
  simpa only [hp,projected,noCond,S.one_edge_entropy hw,sub_zero,mul_zero,sum_const_zero,add_zero,S.subtotal] using h

private theorem copies_entropy {Y : Type*} [Fintype Y] (μ : Law Ω) (X : Ω → Y)
    (I : Type*) [Fintype I] : nats (push (independentLaw (fun _ : I => μ)) (fun a j => X (a j))) =
      (Fintype.card I : ℝ) * nats (push μ X) := by
  rw [independent_map (fun _ : I => μ) (fun _ => X), independent_entropy]
  simp

def repeatedKey (S : Axes d r) (V : Fin d → Type*) [∀ i, Fintype (V i)] (w : Fin r → ℝ)
    (I : Type*) [Fintype I] : Prop :=
  Pattern.KeyInequality (S.grid (V := fun j => I → V j) (fun _ _ => 1)) (S.weights w)

include hw hd in
private theorem repeated_shearer (μ : Law Ω) (X : Ω → (j : Fin d) → V j) (I : Type*) [Fintype I]
    (key : S.repeatedKey V w I) :
    (Fintype.card I : ℝ) * nats (push μ X) ≤
      Fintype.card I * (∑ i, w i * restrictedH μ X (S.coords i)) + log (S.pattern.jointConstant (S.weights w)) := by
  let D := independentLaw (fun _ : I => μ)
  let Y (a : I → Ω) (i : Fin d) (j : I) := X (a j) i
  have weak := S.equation6_3 hw hd D Y key
  have joint : nats (push D Y) = Fintype.card I * nats (push μ X) := by
    trans nats (push D (fun a (j : I) => X (a j)))
    · apply nats_fibers
      intro a b
      simp only [funext_iff,Y]
      exact forall_comm
    · exact copies_entropy μ X I
  have part (i : Fin r) : restrictedH D Y (S.coords i) =
      Fintype.card I * restrictedH μ X (S.coords i) := by
    unfold restrictedH
    trans nats (push D (fun a (j : I) (k : S.coords i) => X (a j) k))
    · apply nats_fibers
      intro a b
      simp only [funext_iff,Y]
      exact forall_comm
    · exact copies_entropy μ (fun a (j : S.coords i) => X a j) I
  rw [←joint]
  apply weak.trans_eq
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [part i, mul_left_comm]

include hw hd in
/-- Tensor the full random vector, retaining all dependence between coordinates of
one copy, and cancel the single additive constant in Equation (6.3). -/
theorem shearer_of_axis_keys (μ : Law Ω) (X : Ω → (j : Fin d) → V j)
    (key : ∀ n : ℕ, S.repeatedKey V w (Fin n)) :
    nats (push μ X) ≤ ∑ i, w i * restrictedH μ X (S.coords i) := by
  apply remove_additive_constant (c := log (S.pattern.jointConstant (S.weights w)))
  intro n
  simpa only [Fintype.card_fin] using repeated_shearer S hw hd μ X (Fin n) (key n)

end
end HypergraphJoints.Axis.Axes
