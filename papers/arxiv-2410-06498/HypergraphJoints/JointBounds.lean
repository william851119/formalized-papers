import HypergraphJoints.GeometricShearer
import HypergraphJoints.SimpleMultiplicity
import HypergraphJoints.FiberLaw

namespace HypergraphJoints.Pattern
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r → Type*} [∀ i, Fintype (L i)] (C : Configuration K H P L)
    {w : H.Edge → ℝ} (hw : H.Covers w) (hd : 0 < d)

private theorem entropy_card {α : Type*} [Fintype α] (μ : Law α) :
    nats μ ≤ log (Fintype.card α) :=
  (support_bound μ).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty μ)))
    (Nat.cast_le.mpr (card_le_univ _)))

include C in
omit [Fintype P] in
private theorem family_card_pos [Nonempty P] (i : Fin r) : 0 < Fintype.card (L i) := by
  let p : P := Classical.arbitrary _
  obtain ⟨T,_⟩ := C.joint p
  obtain ⟨e,he⟩ := H.nonempty i
  exact Fintype.card_pos_iff.mpr ⟨T ⟨i,⟨e,he⟩⟩⟩

include hd in
private theorem averaged (key : KeyInequality C w) (ρ : Law P)
    (ν : (p : P) → Law (C.Witness p)) :
    nats ρ + ∑ p, ρ.mass p * C.logValue hw p (ν p).mass ≤
      (∑ i, H.subtotal w i * log (Fintype.card (L i))) + log (H.jointConstant w) := by
  let μ := fiberLaw ρ ν
  let pt : ((p : P) × C.Witness p) → P := Sigma.fst
  let T (z : (p : P) × C.Witness p) : H.Tuple L := z.2.val
  have geom := geometricShearer_of_allocation C hw hd key μ pt T (fun a _ => a.2.property)
  have joint : push μ pt = ρ := fiberLaw_first ρ ν
  rw [joint] at geom
  have right := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ =>
    mul_le_mul_of_nonneg_left (entropy_card (push (H.sample hw μ i) (H.observation T i)))
      (H.subtotal_nonneg hw i))
  apply le_trans _ (geom.trans (add_le_add_left right _))
  apply le_of_eq
  congr 1
  simp_rw [C.logValue_eq]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let f (p : P) : C.Witness p × H.Class i → L i := H.observation (fun z : C.Witness p => z.val) i
  have cond := fiberLaw_given ρ ν (H.edgeLaw hw i) f
  change given (H.sample hw μ i) (H.observation T i) (fun z => pt z.1) =
    ∑ p, ρ.mass p * nats (push (H.sample hw (ν p) i) (f p)) at cond
  rw [cond, mul_sub, mul_sum]
  simp only [mul_sub,sum_sub_distrib,←mul_assoc]
  have const : ∑ p, ρ.mass p * H.subtotal w i * nats (H.edgeLaw hw i) =
      H.subtotal w i * nats (H.edgeLaw hw i) := by
    rw [←sum_mul,←sum_mul,ρ.total,one_mul]
  rw [const]
  congr 1
  apply sum_congr rfl
  intro p _
  dsimp [f]
  ring

include hd in
/-- Section 3's choice of joint with probability proportional to its multiplicity. -/
theorem multiplicityBound_of_allocation (key : KeyInequality C w) :
    ∑ p, C.multiplicity hw p ≤
      H.jointConstant w * ∏ i, (Fintype.card (L i) : ℝ) ^ H.subtotal w i := by
  cases isEmpty_or_nonempty P with
  | inl h =>
    simp only [Finset.sum_empty,Finset.univ_eq_empty]
    exact mul_nonneg (H.constant_pos hw).le
      (prod_nonneg fun i _ => rpow_nonneg (Nat.cast_nonneg _) _)
  | inr h =>
    let Z := ∑ p, C.multiplicity hw p
    have zp : 0 < Z := sum_pos (fun p _ => C.multiplicity_pos hw p) univ_nonempty
    let ρ : Law P := ⟨fun p => C.multiplicity hw p / Z,
      fun p => (div_pos (C.multiplicity_pos hw p) zp).le, by
        rw [←sum_div]; exact div_self zp.ne'⟩
    have bound := averaged C hw hd key ρ (C.optimalLaw hw)
    have tilt (p : P) : term (ρ.mass p) +
        ρ.mass p * C.logValue hw p (C.optimalLaw hw p).mass = ρ.mass p * log Z := by
      rw [← C.log_multiplicity hw p]
      change -(ρ.mass p * log (C.multiplicity hw p / Z)) + _ = _
      rw [log_div (C.multiplicity_pos hw p).ne' zp.ne']
      ring
    have lhs : nats ρ + ∑ p, ρ.mass p * C.logValue hw p (C.optimalLaw hw p).mass = log Z := by
      rw [nats, ←sum_add_distrib]
      simp_rw [tilt]
      rw [←sum_mul,ρ.total,one_mul]
    rw [lhs] at bound
    have fc (i : Fin r) : 0 < (Fintype.card (L i) : ℝ) := Nat.cast_pos.mpr (family_card_pos C i)
    have rhs : (∑ i, H.subtotal w i * log (Fintype.card (L i))) + log (H.jointConstant w) =
        log (H.jointConstant w * ∏ i, (Fintype.card (L i) : ℝ) ^ H.subtotal w i) := by
      rw [log_mul (H.constant_pos hw).ne' (prod_ne_zero_iff.mpr fun i _ => (rpow_pos_of_pos (fc i) _).ne'),
        log_prod (fun i _ => (rpow_pos_of_pos (fc i) _).ne')]
      simp_rw [log_rpow (fc _)]
      ring
    rw [rhs] at bound
    exact (log_le_log_iff zp (mul_pos (H.constant_pos hw) (prod_pos fun i _ => rpow_pos_of_pos (fc i) _))).mp bound

include hw hd in
/-- The simple-joint estimate in Theorem 1.12. Deterministic witnessing tuples
contribute at least one at each point. -/
theorem simpleBound_of_allocation (key : KeyInequality C w) :
    (Fintype.card P : ℝ) ≤ H.jointConstant w * ∏ i, (Fintype.card (L i) : ℝ) ^ H.subtotal w i := by
  apply le_trans _ (multiplicityBound_of_allocation C hw hd key)
  simpa using sum_le_sum (s := (univ : Finset P)) (fun p _ => C.one_le_multiplicity hw p)

end
end HypergraphJoints.Pattern
