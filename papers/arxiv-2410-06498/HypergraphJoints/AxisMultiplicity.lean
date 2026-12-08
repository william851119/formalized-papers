import HypergraphJoints.AxisGrid
import HypergraphJoints.SimpleMultiplicity
import HypergraphJoints.IndependentCopies

namespace HypergraphJoints.Axis.Axes
open CliquePowers.Entropy Finset Real KKEntropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)]
variable (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) {w : Fin r → ℝ}
    (hw : S.pattern.Covers (S.weights w))

theorem one_edge_entropy (i : Fin r) : nats (S.pattern.edgeLaw hw i) = 0 := by
  let q := S.pattern.edgeLaw hw i
  have mass (e : S.pattern.Class i) : q.mass e = 1 := by
    have h := q.total
    rwa [Fintype.sum_subsingleton _ e] at h
  change nats q = 0
  simp [nats,term,mass]

theorem one_edge_observation {Ω : Type*} [Fintype Ω] (μ : Law Ω) {L : Fin r → Type*}
    [∀ i, Fintype (L i)] (T : Ω → S.pattern.Tuple L) (i : Fin r) :
    push (S.pattern.sample hw μ i) (S.pattern.observation T i) =
      push μ (fun z => (T z ⟨i,default⟩ : L i)) := by
  have eq : S.pattern.observation T i = fun (z : Ω × S.pattern.Class i) => T z.1 ⟨i,default⟩ := by
    funext z
    unfold Pattern.observation
    rw [Subsingleton.elim z.2 (default : S.pattern.Class i)]
  rw [eq]
  exact S.pattern.sample_point hw μ (fun z => (T z ⟨i,default⟩ : L i)) i

/-- Section 6.1. Independent uniform choices among the copies through a point give
the product of the local multiplicities raised to the covering weights. -/
theorem product_le_multiplicity (x : S.Supported f) :
    ∏ i, (f i (S.restrict x.val i) : ℝ) ^ w i ≤ (S.grid f).multiplicity hw x := by
  letI : DecidableEq (Fin r) := Classical.decEq _
  let B (i : Fin r) := Fin (f i (S.restrict x.val i))
  haveI (i : Fin r) : Nonempty (B i) := ⟨⟨0,x.property i⟩⟩
  let D (i : Fin r) : Law (B i) := uniform univ univ_nonempty
  let μ := independentLaw D
  let t (z : (i : Fin r) → B i) : (S.grid f).Witness x :=
    ⟨S.tuple f x z, S.tuple_forms f x z⟩
  let ν := push μ t
  have bound := (S.grid f).le_log_multiplicity hw x ν
  rw [(S.grid f).logValue_eq] at bound
  have ep (i : Fin r) : 0 < (f i (S.restrict x.val i) : ℝ) := Nat.cast_pos.mpr (x.property i)
  have nats_i (i : Fin r) : nats (push (S.pattern.sample hw ν i)
      (S.pattern.observation (fun z : (S.grid f).Witness x => z.val) i)) =
      log (f i (S.restrict x.val i) : ℝ) := by
    rw [S.one_edge_observation hw]
    let attach (b : B i) : S.Copies f i := ⟨S.restrict x.val i,b⟩
    have first : push ν (fun z : (S.grid f).Witness x => (z.val ⟨i,default⟩ : S.Copies f i)) =
        push (D i) attach := by
      rw [show ν = push μ t from rfl, push_comp, ←independent_eval D i, push_comp]
      rfl
    rw [first,nats_push_inj _ _ (fun a b eq => by simpa [attach] using eq)]
    have mass (b : B i) : (D i).mass b = (f i (S.restrict x.val i) : ℝ)⁻¹ := by
      simp [D,B]
    simp only [nats, mass, term, log_inv, mul_neg, neg_neg, sum_const, card_univ, nsmul_eq_mul]
    rw [show Fintype.card (B i) = f i (S.restrict x.val i) from Fintype.card_fin _]
    rw [←mul_assoc,mul_inv_cancel₀ (ep i).ne',one_mul]
  simp only [nats_i,S.one_edge_entropy hw,sub_zero,S.subtotal] at bound
  apply (log_le_log_iff (prod_pos fun i _ => rpow_pos_of_pos (ep i) _) ((S.grid f).multiplicity_pos hw x)).mp
  rw [log_prod (fun i _ => (rpow_pos_of_pos (ep i) _).ne')]
  simpa only [log_rpow (ep _)] using bound

end
end HypergraphJoints.Axis.Axes
