import Rainbow.Entropy.Chain
import Rainbow.Entropy.Domination
import Rainbow.Entropy.Neighbor
import Rainbow.Entropy.Resampling
import Rainbow.Entropy.Bounds
import Rainbow.FiniteSupport

/-! The entropy argument of Chao and Yu, from the actual sampling law to Theorem 1.1. -/

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory

namespace Rainbow.Entropy

open Counting

variable {V : Type u} [Fintype V] {g : Graph V}

section
variable [MeasurableSpace V] [DiscreteMeasurableSpace V]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- The displayed entropy split and the final edge-entropy comparison on page 3.
Here the terms are in nats. Dividing each display by log 2 gives the source's units. -/
theorem source_entropy_steps (hT : 0 < Nat.card (UnorderedTriangles g))
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → Sample g) (hs : Measurable s)
    (draw : IdentDistrib (fun w => (firstTriangle (s w), (s w).2.y)) id ν (Sampling.primaryLaw hT).toMeasure)
    (copy : IdentDistrib (fun w => (secondTriangle (s w), blueEdge (s w)))
      (fun w => (firstTriangle (s w), blueEdge (s w))) ν ν)
    (indep : CondIndepFun (firstTriangle ∘ s) (secondTriangle ∘ s) (blueEdge ∘ s) ν) :
    let D := firstTriangle ∘ s
    let X := fun w => (s w).1
    let U := fun w => (s w).2.y
    let L := blueEdge ∘ s
    let W := fun w => (encode (s w).2).a
    let R := fun w => ((encode (s w).2).edge : Set V)
    let I := fun w => ((s w).2.x2,(s w).2.x1,(s w).2.y,
      (vertices (s w).2.z (s w).2.z1 (s w).2.z2 : Set V))
    let O := fun w => output (encode (s w).2)
    2 * H[D ; ν] = H[I | X ; ν] + H[X ; ν] + H[L ; ν] - 2 * H[U | X ; ν] ∧
    2 * H[D ; ν] = H[O | X ; ν] + H[X ; ν] + H[L ; ν] - 2 * H[U | X ; ν] ∧
    2 * H[D ; ν] ≤ H[W | X ; ν] + H[X ; ν] + H[R ; ν] + H[L ; ν] ∧
    H[W | X ; ν] + H[X ; ν] + H[R ; ν] + H[L ; ν] = H[⟨X,W⟩ ; ν] + H[R ; ν] + H[L ; ν] := by
  intro D X U L W R I O
  obtain ⟨hu, hmean⟩ := Sampling.sampled_neighbor_entropies hT ν s hs draw
  obtain ⟨_, eq⟩ := equation_2_1_of_laws ν s hs indep copy hu
  let A := fun w => input (s w).2
  let J := fun w => ((firstTriangle (s w), (s w).2.y), secondTriangle (s w))
  change 2 * H[D ; ν] = H[J ; ν] + H[L ; ν] - 2 * H[U | X ; ν] at eq
  have split : H[J ; ν] = H[A | X ; ν] + H[X ; ν] := entropy_split_root ν s hs
  have encoding : H[A | X ; ν] = H[O | X ; ν] := sampled_condEntropy_encode ν g s hs
  have order : H[I | X ; ν] = H[A | X ; ν] := swap_input_entropy ν s hs
  have dom := encoded_entropy_le_mean_log_degree g ν s hs
  rw [← hmean] at dom
  change H[O | X ; ν] ≤ H[W | X ; ν] + 2 * H[U | X ; ν] + H[R ; ν] at dom
  have hX : Measurable X := (Measurable.of_discrete (f := fun p : Sample g => p.1)).comp hs
  have hW : Measurable W := (Measurable.of_discrete (f := fun p : Sample g => (encode p.2).a)).comp hs
  have joint := chain_rule' ν hX hW
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end

/-- Theorem 1.1 on a finite vertex type, by the paper's conditional sampling
experiment, injective encoding, entropy identities, and edge support bounds. -/
theorem rainbow_triangle_bound_by_entropy_finite (g : Graph V) :
    Nat.card (UnorderedTriangles g) ^ 2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) := by
  by_cases h : Nat.card (UnorderedTriangles g) = 0
  · simp [h]
  letI : MeasurableSpace V := ⊤
  letI : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have hT := Nat.pos_of_ne_zero h
  obtain ⟨Ω, mΩ, ν, hν, s, hs, draw, copy, indep⟩ := Sampling.source_experiment hT
  letI := mΩ
  letI := hν
  obtain ⟨_, _, bound, joint⟩ := source_entropy_steps hT ν s hs draw copy indep
  exact (final_entropy_bound hT ν s hs draw (bound.trans_eq joint)).2.2.2

omit [Fintype V] in
/-- Theorem 1.1 with finite color classes. Restriction to incident vertices lets
the entropy proof apply even in the presence of infinitely many isolated vertices. -/
theorem rainbow_triangle_bound_by_entropy (g : Graph V)
    [Finite (Edges g .red)] [Finite (Edges g .green)] [Finite (Edges g .blue)] :
    Nat.card (UnorderedTriangles g) ^ 2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) :=
  bound_of_finite_color_classes (fun _ _ graph => rainbow_triangle_bound_by_entropy_finite graph) g

end Rainbow.Entropy
