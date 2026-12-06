import Rainbow.Entropy.SourceProof

/-! The source uses base-two logarithms throughout. The entropy library uses nats. -/

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory

namespace Rainbow.Entropy

/-- Convert an entropy in nats to the base-two units of the paper. -/
noncomputable def inBits (nats : ℝ) : ℝ := nats / Real.log 2

variable {V Ω : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  [MeasurableSpace Ω] {g : Graph V}

theorem joint_chain_bits (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → Sample g) (hs : Measurable s) :
    let D := firstTriangle ∘ s
    let U := fun w => (s w).2.y
    let L := blueEdge ∘ s
    inBits H[⟨D,U⟩ ; ν] = inBits H[L ; ν] + inBits H[D | L ; ν] ∧
    inBits H[⟨D,U⟩ ; ν] = inBits H[D ; ν] + inBits H[U | D ; ν] := by
  obtain ⟨a, b⟩ := joint_chain ν s hs
  exact ⟨by simpa only [inBits, add_div] using congrArg inBits a,
    by simpa only [inBits, add_div] using congrArg inBits b⟩

section experiment

variable (hT : 0 < Nat.card (Counting.UnorderedTriangles g))
  (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → Sample g) (hs : Measurable s)
  (draw : IdentDistrib (fun w => (firstTriangle (s w), (s w).2.y)) id ν (Sampling.primaryLaw hT).toMeasure)
  (copy : IdentDistrib (fun w => (secondTriangle (s w), blueEdge (s w)))
    (fun w => (firstTriangle (s w), blueEdge (s w))) ν ν)
  (indep : CondIndepFun (firstTriangle ∘ s) (secondTriangle ∘ s) (blueEdge ∘ s) ν)

include hT hs draw copy indep

/-- Equation (2.1), including both right-hand sides in bits. -/
theorem equation_2_1_bits :
    let D := firstTriangle ∘ s
    let D' := secondTriangle ∘ s
    let U := fun w => (s w).2.y
    let X := fun w => (s w).1
    let L := blueEdge ∘ s
    2 * inBits H[D ; ν] = inBits H[⟨D,D'⟩ | L ; ν] + 2 * inBits H[L ; ν] - 2 * inBits H[U | X ; ν] ∧
    2 * inBits H[D ; ν] = inBits H[⟨⟨D,U⟩,D'⟩ ; ν] + inBits H[L ; ν] - 2 * inBits H[U | X ; ν] := by
  obtain ⟨hu, _⟩ := Sampling.sampled_neighbor_entropies hT ν s hs draw
  obtain ⟨a, b⟩ := equation_2_1_of_laws ν s hs indep copy hu
  exact ⟨by simpa only [inBits, add_div, sub_div, mul_div_assoc] using congrArg inBits a,
    by simpa only [inBits, add_div, sub_div, mul_div_assoc] using congrArg inBits b⟩

/-- The proof of Theorem 1.1 on page 3, from the entropy split through the green edge pair. -/
theorem source_entropy_steps_bits :
    let D := firstTriangle ∘ s
    let X := fun w => (s w).1
    let U := fun w => (s w).2.y
    let L := blueEdge ∘ s
    let W := fun w => (encode (s w).2).a
    let R := fun w => ((encode (s w).2).edge : Set V)
    let I := fun w => ((s w).2.x2,(s w).2.x1,(s w).2.y,
      (vertices (s w).2.z (s w).2.z1 (s w).2.z2 : Set V))
    let O := fun w => output (encode (s w).2)
    2 * inBits H[D ; ν] = inBits H[I | X ; ν] + inBits H[X ; ν] + inBits H[L ; ν] - 2 * inBits H[U | X ; ν] ∧
    2 * inBits H[D ; ν] = inBits H[O | X ; ν] + inBits H[X ; ν] + inBits H[L ; ν] - 2 * inBits H[U | X ; ν] ∧
    2 * inBits H[D ; ν] ≤ inBits H[W | X ; ν] + inBits H[X ; ν] + inBits H[R ; ν] + inBits H[L ; ν] ∧
    inBits H[W | X ; ν] + inBits H[X ; ν] + inBits H[R ; ν] + inBits H[L ; ν] =
      inBits H[⟨X,W⟩ ; ν] + inBits H[R ; ν] + inBits H[L ; ν] := by
  obtain ⟨a, b, c, d⟩ := source_entropy_steps hT ν s hs draw copy indep
  have hc := div_le_div_of_nonneg_right c (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [inBits, add_div, sub_div, mul_div_assoc] using congrArg inBits a
  · simpa only [inBits, add_div, sub_div, mul_div_assoc] using congrArg inBits b
  · simpa only [inBits, add_div, mul_div_assoc] using hc
  · simpa only [inBits, add_div] using congrArg inBits d

end experiment
end Rainbow.Entropy
