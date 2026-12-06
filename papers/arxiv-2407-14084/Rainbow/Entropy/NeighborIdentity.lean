import Rainbow.Entropy.Neighbor
import Rainbow.Entropy.Chain

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory

namespace Rainbow.Entropy

open Counting

/-- The last two displays before (2.1), measured in bits.  The first-draw
law determines the entropy of the neighbor given the triangle; the copy law
identifies both conditional triangle entropies given the same unordered edge. -/
theorem single_draw_entropy_bits {V Ω : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [MeasurableSpace Ω] {g : Graph V}
    (positive : 0 < Nat.card (UnorderedTriangles g))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → Sample g) (hs : Measurable s)
    (hdraw : IdentDistrib (fun w => (firstTriangle (s w), (s w).2.y)) id
      μ (Sampling.primaryLaw positive).toMeasure)
    (hcopy : IdentDistrib (fun w => (secondTriangle (s w), blueEdge (s w)))
      (fun w => (firstTriangle (s w), blueEdge (s w))) μ μ) :
    let D := firstTriangle ∘ s
    let D' := secondTriangle ∘ s
    let U := fun w => (s w).2.y
    let X := fun w => (s w).1
    let L := blueEdge ∘ s
    let bits := fun h : ℝ => h / Real.log 2
    bits H[U | D ; μ] = bits H[U | X ; μ] ∧
    bits H[D ; μ] = bits H[D | L ; μ] + bits H[L ; μ] - bits H[U | X ; μ] ∧
    bits H[D ; μ] = bits H[D' | L ; μ] + bits H[L ; μ] - bits H[U | X ; μ] := by
  intro D D' U X L bits
  have hu : H[U | D ; μ] = H[U | X ; μ] :=
    (Sampling.sampled_neighbor_entropies positive μ s hs hdraw).1
  have hd : Measurable D := Measurable.of_discrete.comp hs
  have hd' : Measurable D' := Measurable.of_discrete.comp hs
  have hl : Measurable L := Measurable.of_discrete.comp hs
  have hc : H[D' | L ; μ] = H[D | L ; μ] :=
    IdentDistrib.condEntropy_eq hd' hl hd hl hcopy
  obtain ⟨edge, triangle⟩ := joint_chain μ s hs
  change H[⟨D,U⟩ ; μ] = H[L ; μ] + H[D | L ; μ] at edge
  change H[⟨D,U⟩ ; μ] = H[D ; μ] + H[U | D ; μ] at triangle
  have base : H[D ; μ] = H[D | L ; μ] + H[L ; μ] - H[U | X ; μ] := by linarith
  have converted := congrArg bits base
  simp only [bits, sub_div, add_div] at converted
  exact ⟨congrArg bits hu, converted, hc ▸ converted⟩

end Rainbow.Entropy
