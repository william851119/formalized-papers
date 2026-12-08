import HypergraphJoints.Multiplicity

namespace HypergraphJoints.Pattern.Configuration
open Finset CliquePowers.Entropy Real
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] {H : Pattern d r} {L : Fin r → Type*}
    [∀ i, Fintype (L i)] (C : Configuration K H P L) {w : H.Edge → ℝ} (hw : H.Covers w)

private theorem deterministic_marginal (p : P) (T : C.Witness p) (i : Fin r) :
    push (H.sample hw (CliquePowers.Entropy.uniform {T} (singleton_nonempty T)) i)
      (H.observation (fun z : C.Witness p => z.val) i) =
      push (H.edgeLaw hw i) (fun e : H.Class i => (T.val ⟨i,e⟩ : L i)) := by
  apply Law.ext_mass
  intro l
  rw [push_mass, push_mass, Fintype.sum_prod_type]
  simp only [sample, independent, uniform_mass, mem_singleton, card_singleton,
    Nat.cast_one, inv_one, observation]
  have each (S : C.Witness p) :
      (∑ e : H.Class i, if S.val ⟨i,e⟩ = l then
        (if S = T then (1 : ℝ) else 0) * (H.edgeLaw hw i).mass e else 0) =
      if S = T then ∑ e : H.Class i, if T.val ⟨i,e⟩ = l then (H.edgeLaw hw i).mass e else 0
      else 0 := by
    by_cases h : S = T <;> simp [h]
  simp_rw [each]
  simp

theorem deterministic_value (p : P) (T : C.Witness p) :
    C.logValue hw p (CliquePowers.Entropy.uniform {T} (singleton_nonempty T)).mass = 0 := by
  rw [C.logValue_eq]
  apply sum_eq_zero
  intro i _
  rw [C.deterministic_marginal hw p T i,
    nats_push_inj _ _ (T.property.color_injective H L i), sub_self, mul_zero]

theorem one_le_multiplicity (p : P) : 1 ≤ C.multiplicity hw p := by
  let T : C.Witness p := Classical.arbitrary _
  have bound := C.le_log_multiplicity hw p (CliquePowers.Entropy.uniform {T} (singleton_nonempty T))
  rw [C.deterministic_value] at bound
  simpa only [exp_zero, exp_log (C.multiplicity_pos hw p)] using exp_le_exp.mpr bound

/-- A joint with a single realizing tuple has multiplicity one. -/
theorem multiplicity_simple (p : P) [Subsingleton (C.Witness p)] : C.multiplicity hw p = 1 := by
  let T : C.Witness p := Classical.arbitrary _
  have mass : C.optimalLaw hw p = CliquePowers.Entropy.uniform {T} (singleton_nonempty T) := by
    apply Law.ext_mass
    intro s
    have eq : s = T := Subsingleton.elim _ _
    have h : (C.optimalLaw hw p).mass s = 1 := by
      have htotal := (C.optimalLaw hw p).total
      rwa [Fintype.sum_subsingleton _ s] at htotal
    rw [h]
    simp [uniform_mass, eq]
  rw [multiplicity, mass, C.deterministic_value hw p T, exp_zero]

end
end HypergraphJoints.Pattern.Configuration
