import Rainbow.Entropy.Encode
import Rainbow.LocalCount

/-! Conditional subadditivity and the two blue-neighbor entropy bounds on p. 3. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

namespace Rainbow.Entropy

variable {V Ω : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
variable [MeasurableSpace Ω]

/-- Conditional entropy of any blue neighbor, bounded separately in each root fiber. -/
theorem blueNeighbor_condEntropy_le (g : Graph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {root Y : Ω → V} (hroot : Measurable root) (hY : Measurable Y)
    (blue : ∀ ω, g.color (root ω) (Y ω) = some .blue) :
    H[Y | root ; μ] ≤ ∑ x : V, μ.real (root ⁻¹' {x}) * Real.log (Nat.card (Counting.Neighbors g x .blue)) := by
  classical
  rw [condEntropy_eq_sum_fintype Y root μ hroot]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (measureReal_nonneg)
  have hx : ∀ᵐ ω ∂μ[| root ← x], root ω = x := by
    rw [ae_iff, cond_apply (hroot (.singleton _))]
    change (μ (root ⁻¹' {x}))⁻¹ * μ (root ⁻¹' {x} ∩ (root ⁻¹' {x})ᶜ) = 0
    rw [Set.inter_compl_self, measure_empty, mul_zero]
  apply entropy_le_log_card_of_mem_finite (A := {y | g.color x y = some .blue}) (Set.toFinite _) hY
  filter_upwards [hx] with ω h
  exact h ▸ blue ω

private theorem cond_pair_le {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
    [Finite S] [Finite T] [Finite U]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    H[(fun ω => (X ω, Y ω)) | Z ; μ] ≤ H[X | Z ; μ] + H[Y | Z ; μ] := by
  have h := cond_chain_rule' μ hX hY hZ
  have hmono := entropy_submodular μ hY hX hZ
  exact h.le.trans (add_le_add le_rfl hmono)

/-- Conditional subadditivity in the proof of Theorem 1.1, with the four
output coordinates of the encoding kept in their order. -/
theorem output_conditional_subadditivity (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w s₁ s₂ root : Ω → V} {Lr : Ω → Set V}
    (hw : Measurable w) (h₁ : Measurable s₁) (h₂ : Measurable s₂)
    (hr : Measurable Lr) (hx : Measurable root) :
    H[(fun ω => (w ω, s₁ ω, s₂ ω, Lr ω)) | root ; μ] ≤
      H[w | root ; μ] + H[s₁ | root ; μ] + H[s₂ | root ; μ] + H[Lr | root ; μ] := by
  have ha := cond_pair_le μ hw (h₁.prodMk (h₂.prodMk hr)) hx
  have hb := cond_pair_le μ h₁ (h₂.prodMk hr) hx
  have hc := cond_pair_le μ h₂ hr hx
  have h := ha.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl hc)))
  simpa only [add_assoc] using h

/-- The root-fiber upper bound before substituting the uniform neighbor entropy.
All terms here use PFR's natural logarithm. -/
theorem output_entropy_le_mean_log_degree (g : Graph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w s₁ s₂ root : Ω → V} {Lr : Ω → Set V}
    (hw : Measurable w) (h₁ : Measurable s₁) (h₂ : Measurable s₂)
    (hr : Measurable Lr) (hx : Measurable root)
    (blue₁ : ∀ ω, g.color (root ω) (s₁ ω) = some .blue)
    (blue₂ : ∀ ω, g.color (root ω) (s₂ ω) = some .blue) :
    H[(fun ω => (w ω, s₁ ω, s₂ ω, Lr ω)) | root ; μ] ≤
      H[w | root ; μ] +
        2 * (∑ x : V, μ.real (root ⁻¹' {x}) * Real.log (Nat.card (Counting.Neighbors g x .blue))) +
        H[Lr ; μ] := by
  have h := output_conditional_subadditivity μ hw h₁ h₂ hr hx
  have hblue₁ := blueNeighbor_condEntropy_le g μ hx h₁ blue₁
  have hblue₂ := blueNeighbor_condEntropy_le g μ hx h₂ blue₂
  have hred := condEntropy_le_entropy μ hr hx
  linarith

theorem encoded_entropy_le_mean_log_degree (g : Graph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → Sample g) (hs : Measurable s) :
    H[(fun ω => output (encode (s ω).2)) | (fun ω => (s ω).1) ; μ] ≤
      H[(fun ω => (encode (s ω).2).a) | (fun ω => (s ω).1) ; μ] +
        2 * (∑ x : V, μ.real ((fun ω => (s ω).1) ⁻¹' {x}) *
          Real.log (Nat.card (Counting.Neighbors g x .blue))) +
        H[(fun ω => ((encode (s ω).2).edge : Set V)) ; μ] := by
  have obs (f : Sample g → V) : Measurable (f ∘ s) :=
    Measurable.of_discrete.comp hs
  have hr : Measurable (fun ω => ((encode (s ω).2).edge : Set V)) :=
    (Measurable.of_discrete (f := fun p : Sample g => ((encode p.2).edge : Set V))).comp hs
  exact output_entropy_le_mean_log_degree g μ
    (obs (fun p => (encode p.2).a)) (obs (fun p => (encode p.2).b1))
    (obs (fun p => (encode p.2).b2)) hr (obs (fun p => p.1))
    (fun ω => (encode (s ω).2).blue1) (fun ω => (encode (s ω).2).blue2)

/-- The final domination step in bits, given the fiber-entropy identity for the
uniformly sampled neighbor u. The separate sampling proof supplies uniformMean. -/
theorem encoded_entropy_le_uniform_bits (g : Graph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → Sample g) (hs : Measurable s)
    (uniformMean : H[(fun ω => (s ω).2.y) | (fun ω => (s ω).1) ; μ] =
      ∑ x : V, μ.real ((fun ω => (s ω).1) ⁻¹' {x}) * Real.log (Nat.card (Counting.Neighbors g x .blue))) :
    H[(fun ω => output (encode (s ω).2)) | (fun ω => (s ω).1) ; μ] / Real.log 2 ≤
      H[(fun ω => (encode (s ω).2).a) | (fun ω => (s ω).1) ; μ] / Real.log 2 +
        2 * (H[(fun ω => (s ω).2.y) | (fun ω => (s ω).1) ; μ] / Real.log 2) +
        H[(fun ω => ((encode (s ω).2).edge : Set V)) ; μ] / Real.log 2 := by
  have h := encoded_entropy_le_mean_log_degree g μ s hs
  rw [← uniformMean] at h
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_div_of_nonneg_right h hpos.le).trans_eq (by ring)

end Rainbow.Entropy
