import Rainbow.Entropy.Bits

/-! Both comparisons in the conditional subadditivity argument on page 3. -/

namespace Rainbow.Entropy

open Counting MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u v
variable {V : Type u} {Ω : Type v} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  [MeasurableSpace Ω] {g : Graph V}

/-- The four marginal entropies bound the encoded entropy. Replacing the
two blue-neighbor terms by the uniform conditional entropy and forgetting
the conditioning on the red edge gives the second upper bound. -/
theorem encoded_marginal_bounds_bits (hT : 0 < Nat.card (UnorderedTriangles g))
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → Sample g) (hs : Measurable s)
    (draw : IdentDistrib (fun w => (firstTriangle (s w), (s w).2.y)) id ν (Sampling.primaryLaw hT).toMeasure) :
    let X := fun w => (s w).1
    let U := fun w => (s w).2.y
    let W := fun w => (encode (s w).2).a
    let B₁ := fun w => (encode (s w).2).b1
    let B₂ := fun w => (encode (s w).2).b2
    let R := fun w => ((encode (s w).2).edge : Set V)
    let O := fun w => output (encode (s w).2)
    inBits H[O | X ; ν] ≤ inBits H[W | X ; ν] + inBits H[B₁ | X ; ν] +
      inBits H[B₂ | X ; ν] + inBits H[R | X ; ν] ∧
    inBits H[W | X ; ν] + inBits H[B₁ | X ; ν] + inBits H[B₂ | X ; ν] + inBits H[R | X ; ν] ≤
      inBits H[W | X ; ν] + 2 * inBits H[U | X ; ν] + inBits H[R ; ν] := by
  intro X U W B₁ B₂ R O
  have obs {A : Type u} [MeasurableSpace A] (f : Sample g → A) : Measurable (f ∘ s) :=
    Measurable.of_discrete.comp hs
  have hX : Measurable X := obs (fun p => p.1)
  have hW : Measurable W := obs (fun p => (encode p.2).a)
  have h₁ : Measurable B₁ := obs (fun p => (encode p.2).b1)
  have h₂ : Measurable B₂ := obs (fun p => (encode p.2).b2)
  have hR : Measurable R := obs (fun p => ((encode p.2).edge : Set V))
  have a := output_conditional_subadditivity ν hW h₁ h₂ hR hX
  have b₁ := blueNeighbor_condEntropy_le g ν hX h₁ (fun w => (encode (s w).2).blue1)
  have b₂ := blueNeighbor_condEntropy_le g ν hX h₂ (fun w => (encode (s w).2).blue2)
  have mean := (Sampling.sampled_neighbor_entropies hT ν s hs draw).2
  have r := condEntropy_le_entropy ν hR hX
  have b : H[W | X ; ν] + H[B₁ | X ; ν] + H[B₂ | X ; ν] + H[R | X ; ν] ≤
      H[W | X ; ν] + 2 * H[U | X ; ν] + H[R ; ν] := by
    change H[U | X ; ν] = _ at mean
    rw [← mean] at b₁ b₂
    linarith
  have log_nonneg := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  constructor
  · simpa only [inBits, add_div] using div_le_div_of_nonneg_right a log_nonneg
  · simpa only [inBits, add_div, mul_div_assoc] using div_le_div_of_nonneg_right b log_nonneg

end Rainbow.Entropy
