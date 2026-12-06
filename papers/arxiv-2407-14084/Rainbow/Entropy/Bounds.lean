import Rainbow.Entropy.Variables
import Rainbow.Incidence

/-! The three terminal support bounds, uniform triangle entropy, and exponentiation in §2.1. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

namespace Rainbow.Entropy

open Counting
variable {V Ω : Type*} {g : Graph V} [Fintype V]

private def pairNeighborEquiv (g : Graph V) (c : Color) :
    {p : V × V // g.color p.1 p.2 = some c} ≃ ((x : V) × Neighbors g x c) where
  toFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv p := by obtain ⟨⟨_, _⟩, _⟩ := p; rfl
  right_inv p := by obtain ⟨_, ⟨_, _⟩⟩ := p; rfl

/-- Both orientations of each green edge are possible ordered pairs. -/
theorem card_oriented_edges (g : Graph V) (c : Color) :
    Nat.card {p : V × V // g.color p.1 p.2 = some c} = 2 * Nat.card (Edges g c) := by
  classical
  rw [Nat.card_congr (pairNeighborEquiv g c), Nat.card_sigma, degree_sum]

section randomVariables

variable [MeasurableSpace Ω] [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem green_pair_entropy_le (μ : Measure Ω) (s : Ω → Sample g) (hs : Measurable s) :
    H[(fun ω => ((s ω).1, (encode (s ω).2).a)) ; μ] ≤
      Real.log (2 * (Nat.card (Edges g .green) : ℝ)) := by
  have h := entropy_le_log_card_of_mem_finite
    (A := {p : V × V | g.color p.1 p.2 = some .green}) (Set.toFinite _)
    (μ := μ) ((Measurable.of_discrete (f := fun p : Sample g => (p.1, (encode p.2).a))).comp hs)
    (Filter.Eventually.of_forall fun ω => (encode (s ω).2).green)
  simpa only [Set.coe_setOf, card_oriented_edges, Nat.cast_mul, Nat.cast_ofNat] using h

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem edge_entropy_le (μ : Measure Ω) (c : Color) (e : Ω → Set V) (he : Measurable e)
    (h : ∀ ω, ∃ a b, e ω = endpoints a b ∧ g.color a b = some c) :
    H[e ; μ] ≤ Real.log (Nat.card (Edges g c)) :=
  entropy_le_log_card_of_mem_finite
    (A := {v : Set V | ∃ a b, v = endpoints a b ∧ g.color a b = some c})
    (Set.toFinite _) he (Filter.Eventually.of_forall h)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem red_edge_entropy_le (μ : Measure Ω) (s : Ω → Sample g) (hs : Measurable s) :
    H[(fun ω => ((encode (s ω).2).edge : Set V)) ; μ] ≤ Real.log (Nat.card (Edges g .red)) :=
  edge_entropy_le μ .red _ ((Measurable.of_discrete (f := fun p : Sample g => ((encode p.2).edge : Set V))).comp hs)
    (fun ω => (encode (s ω).2).red)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem blue_edge_entropy_le (μ : Measure Ω) (s : Ω → Sample g) (hs : Measurable s) :
    H[(fun ω => blueEdge (s ω)) ; μ] ≤ Real.log (Nat.card (Edges g .blue)) :=
  edge_entropy_le μ .blue _ ((Measurable.of_discrete (f := blueEdge (g := g))).comp hs)
    (fun ω => ⟨(s ω).1, (s ω).2.y, rfl, (s ω).2.blue⟩)

omit [DiscreteMeasurableSpace V] in
/-- Uniformity of the first triangle in the actual primary draw gives H(Δ) = ln T. -/
theorem primary_triangle_entropy (positive : 0 < Nat.card (UnorderedTriangles g)) :
    H[Prod.fst ; (Sampling.primaryLaw positive).toMeasure] = Real.log (Nat.card (UnorderedTriangles g)) := by
  classical
  let D := UnorderedTriangles g
  have uniform : IsUniform ((Finset.univ : Finset D) : Set D) id (Sampling.triangleLaw positive).toMeasure := by
    constructor
    · intro x _ y _
      change (Sampling.triangleLaw positive).toMeasure {x} = (Sampling.triangleLaw positive).toMeasure {y}
      simp only [PMF.toMeasure_apply_singleton _ _ (.singleton _), Sampling.triangleLaw_apply]
    · simp
  rw [entropy_def, PMF.toMeasure_map _ _ measurable_fst, Sampling.primaryLaw_triangleMarginal]
  simpa [entropy_def, Nat.card_eq_fintype_card, D] using uniform.entropy_eq measurable_id

/-- Substitute the three colored support bounds in the entropy inequality before exponentiation. -/
theorem support_log_bound (μ : Measure Ω) (s : Ω → Sample g) (hs : Measurable s)
    (triangle_entropy : H[firstTriangle ∘ s ; μ] = Real.log (Nat.card (UnorderedTriangles g)))
    (entropy_bound : 2 * H[firstTriangle ∘ s ; μ] ≤
      H[(fun ω => ((s ω).1, (encode (s ω).2).a)) ; μ] +
      H[(fun ω => ((encode (s ω).2).edge : Set V)) ; μ] + H[blueEdge ∘ s ; μ]) :
    2 * Real.log (Nat.card (UnorderedTriangles g)) ≤
      Real.log (2 * (Nat.card (Edges g .green) : ℝ)) +
      Real.log (Nat.card (Edges g .red)) + Real.log (Nat.card (Edges g .blue)) := by
  rw [← triangle_entropy]
  exact entropy_bound.trans (add_le_add (add_le_add (green_pair_entropy_le μ s hs)
    (red_edge_entropy_le μ s hs)) (blue_edge_entropy_le μ s hs))

end randomVariables

private theorem edge_counts_pos (ht : 0 < Nat.card (UnorderedTriangles g)) :
    (0 : ℝ) < Nat.card (Edges g .red) ∧ (0 : ℝ) < Nat.card (Edges g .green) ∧
    (0 : ℝ) < Nat.card (Edges g .blue) := by
  classical
  obtain ⟨d⟩ := (Nat.card_pos_iff.mp ht).1
  obtain ⟨x, y, z, _, ord, _⟩ := exists_unique_orientation d.property
  have edge_pos (c : Color) (a b : V) (hc : g.color a b = some c) : (0 : ℝ) < Nat.card (Edges g c) := by
    have : Nonempty (Edges g c) := ⟨⟨endpoints a b, a, b, rfl, hc⟩⟩
    exact_mod_cast Nat.card_pos_iff.mpr ⟨this, inferInstance⟩
  exact ⟨edge_pos .red y z ord.2.1, edge_pos .green x z ord.2.2, edge_pos .blue x y ord.1⟩

private theorem log_edge_product (ht : 0 < Nat.card (UnorderedTriangles g)) :
    Real.log (2 * (Nat.card (Edges g .red) : ℝ) * Nat.card (Edges g .green) * Nat.card (Edges g .blue)) =
      Real.log (2 * (Nat.card (Edges g .green) : ℝ)) + Real.log (Nat.card (Edges g .red)) +
      Real.log (Nat.card (Edges g .blue)) := by
  obtain ⟨hr,hg,hb⟩ := edge_counts_pos ht
  have hp : (0 : ℝ) < 2 * (Nat.card (Edges g .green) : ℝ) := by positivity
  rw [mul_right_comm (2:ℝ) (Nat.card (Edges g .red)) (Nat.card (Edges g .green)),
    Real.log_mul (mul_pos hp hr).ne' hb.ne', Real.log_mul hp.ne' hr.ne']

/-- The log inequality on nonempty graphs gives the integer bound, including zero triangles. -/
theorem count_bound_of_log (g : Graph V)
    (bound : 0 < Nat.card (UnorderedTriangles g) →
      2 * Real.log (Nat.card (UnorderedTriangles g)) ≤
      Real.log (2 * (Nat.card (Edges g .green) : ℝ)) +
      Real.log (Nat.card (Edges g .red)) + Real.log (Nat.card (Edges g .blue))) :
    Nat.card (UnorderedTriangles g) ^ 2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) := by
  classical
  by_cases h : Nat.card (UnorderedTriangles g) = 0
  · rw [h]
    exact Nat.zero_le _
  have ht := Nat.pos_of_ne_zero h
  obtain ⟨hr,hg,hb⟩ := edge_counts_pos ht
  have ht' : (0 : ℝ) < Nat.card (UnorderedTriangles g) := by exact_mod_cast ht
  have logs : Real.log ((Nat.card (UnorderedTriangles g) : ℝ)^2) ≤
      Real.log (2 * (Nat.card (Edges g .red) : ℝ) * Nat.card (Edges g .green) * Nat.card (Edges g .blue)) := by
    rw [Real.log_pow, log_edge_product ht]
    simpa only [Nat.cast_ofNat] using bound ht
  have hreal := (Real.log_le_log_iff (pow_pos ht' 2) (mul_pos (mul_pos (mul_pos (by norm_num) hr) hg) hb)).mp logs
  exact_mod_cast hreal

section finalization

variable [MeasurableSpace Ω] [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The last display on p. 3, with the natural logarithms divided by ln 2 to give bits. -/
theorem final_entropy_bound (hT : 0 < Nat.card (UnorderedTriangles g))
    (ν : Measure Ω) (s : Ω → Sample g) (hs : Measurable s)
    (draw : IdentDistrib (fun w => (firstTriangle (s w), (s w).2.y)) id ν (Sampling.primaryLaw hT).toMeasure)
    (bound : 2 * H[firstTriangle ∘ s ; ν] ≤ H[(fun w => ((s w).1, (encode (s w).2).a)) ; ν] +
      H[(fun w => ((encode (s w).2).edge : Set V)) ; ν] + H[blueEdge ∘ s ; ν]) :
    Real.log ((Nat.card (UnorderedTriangles g) : ℝ)^2) / Real.log 2 =
      2 * (H[firstTriangle ∘ s ; ν] / Real.log 2) ∧
    2 * (H[firstTriangle ∘ s ; ν] / Real.log 2) ≤
      Real.log (2 * (Nat.card (Edges g .green) : ℝ)) / Real.log 2 +
      Real.log (Nat.card (Edges g .red)) / Real.log 2 + Real.log (Nat.card (Edges g .blue)) / Real.log 2 ∧
    Real.log (2 * (Nat.card (Edges g .green) : ℝ)) / Real.log 2 +
      Real.log (Nat.card (Edges g .red)) / Real.log 2 + Real.log (Nat.card (Edges g .blue)) / Real.log 2 =
      Real.log (2 * (Nat.card (Edges g .red) : ℝ) * Nat.card (Edges g .green) * Nat.card (Edges g .blue)) /
      Real.log 2 ∧
    Nat.card (UnorderedTriangles g)^2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) := by
  have hΔ : H[firstTriangle ∘ s ; ν] = Real.log (Nat.card (UnorderedTriangles g)) :=
    (draw.comp measurable_fst).entropy_congr.trans (primary_triangle_entropy hT)
  have logs := support_log_bound ν s hs hΔ bound
  refine ⟨?_, ?_, ?_, count_bound_of_log g (fun _ => logs)⟩
  · rw [Real.log_pow, hΔ, Nat.cast_ofNat, mul_div_assoc]
  · rw [hΔ, ← add_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right logs (Real.log_nonneg (by norm_num))
  · rw [← add_div, ← add_div, log_edge_product hT]

end finalization

end Rainbow.Entropy
