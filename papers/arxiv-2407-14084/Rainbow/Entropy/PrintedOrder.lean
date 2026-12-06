import Rainbow.Entropy.Resampling

/-! The literal membership assertion on page 2, tested on the paper's probability experiment. -/

namespace Rainbow.Sampling

open Counting Entropy MeasureTheory ProbabilityTheory Function
open scoped Classical ProbabilityTheory

universe u

/-- Coordinates of the printed tuple: only the two nonroot vertices of the first triangle are transposed. -/
def printedTupleOccurs {V : Type u} {g : Graph V} (s : Sample g) : Prop :=
  ∃ t : Source g s.1, t.x1 = s.2.x2 ∧ t.x2 = s.2.x1 ∧ t.y = s.2.y ∧
    t.z = s.2.z ∧ t.z1 = s.2.z1 ∧ t.z2 = s.2.z2

/-- The literal p. 2 claim under the §2.1 law, allowing even a null set of exceptions. -/
def printedOrderClaim : Prop :=
  ∀ (V : Type u) [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (g : Graph V)
    (positive : 0 < Nat.card (UnorderedTriangles g)) (Ω : Type u) [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (p : Ω → Sample g), Measurable p →
    IdentDistrib (fun w => (firstTriangle (p w), (p w).2.y)) id ν (primaryLaw positive).toMeasure →
    IdentDistrib (fun w => (secondTriangle (p w), blueEdge (p w)))
      (fun w => (firstTriangle (p w), blueEdge (p w))) ν ν →
    CondIndepFun (firstTriangle ∘ p) (secondTriangle ∘ p) (blueEdge ∘ p) ν →
    ∀ᵐ w ∂ν, printedTupleOccurs (p w)

/-- The three-vertex rainbow triangle has a nonempty sampling law, and its printed tuple always fails. -/
theorem refute_printedOrderClaim : ¬ printedOrderClaim.{u} := by
  classical
  intro printed
  letI : Fintype Example.Vertex := ⟨{.r, .g, .b}, by intro v; cases v <;> simp⟩
  let W := ULift.{u} Example.Vertex
  letI : MeasurableSpace W := ⊤
  letI : DiscreteMeasurableSpace W := ⟨fun _ => trivial⟩
  let g : Graph W := ⟨fun x y => Example.triangle.color x.down y.down,
    fun x y => Example.triangle.symm x.down y.down, fun x => Example.triangle.loopless x.down⟩
  have tri : Ordered g ⟨.r⟩ ⟨.g⟩ ⟨.b⟩ := ⟨rfl, rfl, rfl⟩
  have positive : 0 < Nat.card (UnorderedTriangles g) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨_, ordered_isRainbow tri⟩⟩, inferInstance⟩
  obtain ⟨Ω, mΩ, ν, hν, p, hp, primary, same, indep⟩ := source_experiment positive
  letI := mΩ
  letI := hν
  obtain ⟨w, t, hx, hy, _⟩ := (printed W g positive Ω ν p hp primary same indep).exists
  exact printedOrder_impossible (p w).2.first ⟨t, hx, hy⟩

end Rainbow.Sampling
