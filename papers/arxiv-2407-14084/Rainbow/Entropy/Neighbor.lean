import Rainbow.Sampling
import PFR.ForMathlib.Entropy.Basic
import Rainbow.Entropy.Variables

/-! Conditional uniformity of the added blue neighbor in the primary draw. -/

open MeasureTheory ProbabilityTheory Function
open scoped Classical ENNReal ProbabilityTheory BigOperators

namespace Rainbow.Sampling

open Rainbow.Counting

variable {V : Type u} {g : Graph V} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

private abbrev Tri (g : Graph V) := UnorderedTriangles g
private abbrev Outcome (g : Graph V) := Tri g × V
private noncomputable abbrev law (h : 0 < Nat.card (Tri g)) : Measure (Outcome g) := (primaryLaw h).toMeasure

omit [DiscreteMeasurableSpace V] in
private theorem triangle_event (h : 0 < Nat.card (Tri g)) (s : Set (Tri g)) :
    law h (Prod.fst ⁻¹' s) = (triangleLaw h).toMeasure s := by
  rw [← primaryLaw_triangleMarginal h]
  exact (PMF.toMeasure_map_apply _ _ _ measurable_fst (.of_discrete)).symm

omit [DiscreteMeasurableSpace V] in
private theorem triangle_event_ne_zero (h : 0 < Nat.card (Tri g)) (s : Set (Tri g))
    {d : Tri g} (hd : d ∈ s) : law h (Prod.fst ⁻¹' s) ≠ 0 := by
  intro hz
  rw [triangle_event, PMF.toMeasure_apply_eq_zero_iff _ .of_discrete, Set.disjoint_left] at hz
  exact hz (by change triangleLaw h d ≠ 0; simp [triangleLaw_apply]) hd

/-- Conditioning the added vertex on any nonempty set of triangles with the
same root gives the common blue-neighbor distribution. -/
theorem neighborLaw_of_condition (h : 0 < Nat.card (UnorderedTriangles g))
    (s : Set (UnorderedTriangles g)) (d : UnorderedTriangles g) (hd : d ∈ s)
    (hs : ∀ d' ∈ s, root d' = root d) :
    (((primaryLaw h).toMeasure[|Prod.fst ⁻¹' s]).map Prod.snd) = (neighborLaw d).toMeasure := by
  classical
  let E : Set (Outcome g) := Prod.fst ⁻¹' s
  have mass : law h E ≠ 0 := triangle_event_ne_zero h s hd
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply measurable_snd (.singleton _), cond_apply .of_discrete,
    PMF.toMeasure_apply_singleton _ _ (.singleton _)]
  change (law h E)⁻¹ * law h (E ∩ Prod.snd ⁻¹' {v}) = neighborLaw d v
  have hfactor : law h (E ∩ Prod.snd ⁻¹' {v}) = law h E * neighborLaw d v := by
    rw [show law h E = (triangleLaw h).toMeasure s from triangle_event h s]
    rw [PMF.toMeasure_apply _ .of_discrete, PMF.toMeasure_apply _ .of_discrete,
      tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d' _
    by_cases ha : d' ∈ s
    · have same := neighborLaw_eq_of_root_eq (hs d' ha)
      simp [E, Set.indicator, ha, primaryLaw_apply, same]
    · simp [E, Set.indicator, ha]
  rw [hfactor, ← mul_assoc, ENNReal.inv_mul_cancel mass (measure_ne_top _ _), one_mul]

private theorem neighbor_entropy (d : UnorderedTriangles g) :
    measureEntropy ((neighborLaw d).toMeasure) =
      Real.log (Nat.card (Neighbors g (root d) .blue)) := by
  classical
  let B := blueNeighbors g (root d)
  have uni : IsUniform (B : Set V) id (neighborLaw d).toMeasure := by
    constructor
    · intro x hx y hy
      change (neighborLaw d).toMeasure {x} = (neighborLaw d).toMeasure {y}
      simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      change x ∈ B at hx
      change y ∈ B at hy
      change PMF.uniformOfFinset B _ x = PMF.uniformOfFinset B _ y
      simp [hx, hy]
    · change (neighborLaw d).toMeasure (B : Set V)ᶜ = 0
      rw [PMF.toMeasure_apply_eq_zero_iff _ .of_discrete]
      simp only [neighborLaw, PMF.support_uniformOfFinset]
      exact disjoint_compl_right
  have hc : Nat.card (Neighbors g (root d) .blue) = B.card := by
    simp [Nat.card_eq_fintype_card, Neighbors, B, blueNeighbors, Fintype.card_subtype]
  rw [hc]
  simpa [entropy_def] using uni.entropy_eq measurable_id

private theorem entropy_on_fiber (h : 0 < Nat.card (Tri g))
    {K : Type*} [MeasurableSpace K] [DiscreteMeasurableSpace K] (key : Tri g → K)
    (d : Tri g) (hroot : ∀ t, key t = key d → root t = root d) :
    H[Prod.snd | (key ∘ Prod.fst) ← key d ; law h] =
      Real.log (Nat.card (Neighbors g (root d) .blue)) := by
  change measureEntropy (((law h)[|Prod.fst ⁻¹' (key ⁻¹' {key d})]).map Prod.snd) = _
  rw [neighborLaw_of_condition h (key ⁻¹' {key d}) d rfl hroot, neighbor_entropy]

private theorem entropy_as_integral (h : 0 < Nat.card (Tri g))
    {K : Type*} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Finite K]
    (key : Tri g → K) (hroot : ∀ a b, key a = key b → root a = root b) :
    H[Prod.snd | (key ∘ Prod.fst) ; law h] =
      ∫ ω : Outcome g, Real.log (Nat.card (Neighbors g (root ω.1) .blue)) ∂(law h) := by
  rw [condEntropy_def, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => entropy_on_fiber h key ω.1 (fun t => hroot t ω.1))

/-- The first identity after the chain rules in §2.1, for the actual primary sampling law. -/
theorem entropy_neighbor_given_triangle_eq (h : 0 < Nat.card (UnorderedTriangles g)) :
    H[Prod.snd | Prod.fst ; (primaryLaw h).toMeasure] =
      H[Prod.snd | (root ∘ Prod.fst) ; (primaryLaw h).toMeasure] :=
  (entropy_as_integral h id (fun _ _ eq => congrArg root eq)).trans
    (entropy_as_integral h root (fun _ _ eq => eq)).symm

/-- The conditional entropy is the root-weighted mean log blue degree (in nats).
Dividing both sides by log 2 gives the paper's bit convention. -/
theorem entropy_neighbor_given_root (h : 0 < Nat.card (UnorderedTriangles g)) :
    H[Prod.snd | (root ∘ Prod.fst) ; (primaryLaw h).toMeasure] =
      ∑ x : V, (primaryLaw h).toMeasure.real ((root ∘ Prod.fst) ⁻¹' {x}) *
        Real.log (Nat.card (Neighbors g x .blue)) := by
  rw [entropy_as_integral h root (fun _ _ eq => eq)]
  let f (x : V) : ℝ := Real.log (Nat.card (Neighbors g x .blue))
  have hi := integral_map (μ := law h) (f := f)
    (Measurable.of_discrete (f := (root (g := g) ∘ Prod.fst))).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable
  change (∫ ω : Outcome g, f ((root ∘ Prod.fst) ω) ∂(law h)) = _
  rw [← hi, integral_fintype _ .of_finite]
  simp [smul_eq_mul, map_measureReal_apply Measurable.of_discrete (.singleton _), f]

/-- The unordered red edge of the first triangle, opposite its root. -/
noncomputable def triangleRedEdge (d : UnorderedTriangles g) : Edges g .red :=
  let p := ((rootedTriangleEquiv g).symm d).2
  ⟨endpoints p.val.1 p.val.2, p.val.1, p.val.2, rfl, p.property.2.1⟩

/-- The independence stipulated in the sampling rule: given vᵣ, u and the
opposite red edge ℓᵣ are conditionally independent. -/
theorem neighbor_red_condIndepFun (h : 0 < Nat.card (UnorderedTriangles g)) :
    ProbabilityTheory.CondIndepFun Prod.snd (triangleRedEdge ∘ Prod.fst)
      (root ∘ Prod.fst) (primaryLaw h).toMeasure := by
  let X := (Prod.snd : Outcome g → V)
  let Y := triangleRedEdge ∘ (Prod.fst : Outcome g → Tri g)
  let Z := root ∘ (Prod.fst : Outcome g → Tri g)
  letI : FiniteRange X := ⟨Set.toFinite _⟩
  letI : FiniteRange Y := ⟨Set.toFinite _⟩
  letI : FiniteRange Z := ⟨Set.toFinite _⟩
  change ProbabilityTheory.CondIndepFun X Y Z (law h)
  have hX : Measurable X := Measurable.of_discrete
  have hY : Measurable Y := Measurable.of_discrete
  have hZ : Measurable Z := Measurable.of_discrete
  apply (condMutualInfo_eq_zero (Z := Z) (μ := law h) hX hY).mp
  rw [condMutualInfo_eq' hX hY hZ]
  let key (d : UnorderedTriangles g) := (triangleRedEdge d, root d)
  change H[Prod.snd | (root ∘ Prod.fst) ; law h] - H[Prod.snd | (key ∘ Prod.fst) ; law h] = 0
  rw [entropy_as_integral h root (fun _ _ eq => eq),
    entropy_as_integral h key (fun _ _ eq => congrArg Prod.snd eq), sub_self]

local instance (g : Graph V) : MeasurableSpace (Entropy.Sample g) := ⊤
local instance (g : Graph V) : DiscreteMeasurableSpace (Entropy.Sample g) := ⟨fun _ => trivial⟩

/-- These entropy formulas hold on any probability space carrying the
prescribed first-draw law, including the paper's conditionally resampled pair. -/
theorem sampled_neighbor_entropies (h : 0 < Nat.card (UnorderedTriangles g))
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Ω → Entropy.Sample g) (hs : Measurable s)
    (hdraw : IdentDistrib (fun w => (Entropy.firstTriangle (s w), (s w).2.y))
      id ν (primaryLaw h).toMeasure) :
    H[(fun w => (s w).2.y) | (fun w => Entropy.firstTriangle (s w)) ; ν] =
      H[(fun w => (s w).2.y) | (fun w => (s w).1) ; ν] ∧
    H[(fun w => (s w).2.y) | (fun w => (s w).1) ; ν] =
      ∑ x : V, ν.real ((fun w => (s w).1) ⁻¹' {x}) * Real.log (Nat.card (Neighbors g x .blue)) := by
  let U (w : Ω) := (s w).2.y
  let D (w : Ω) := Entropy.firstTriangle (s w)
  let R (w : Ω) := (s w).1
  let Z := root ∘ (Prod.fst : Outcome g → Tri g)
  have hu : Measurable U := (Measurable.of_discrete (f := fun t : Entropy.Sample g => t.2.y)).comp hs
  have hd : Measurable D := (Measurable.of_discrete (f := Entropy.firstTriangle (g := g))).comp hs
  have hr : Measurable R := (Measurable.of_discrete (f := fun t : Entropy.Sample g => t.1)).comp hs
  have hUD : IdentDistrib (fun w => (U w, D w)) (fun p : Outcome g => (p.2, p.1)) ν (law h) :=
    hdraw.comp measurable_swap
  have hUR : IdentDistrib (fun w => (U w, R w)) (fun p : Outcome g => (p.2, Z p)) ν (law h) := by
    simpa [Function.comp_def, U, R, Z, Entropy.first_root] using
      hdraw.comp (Measurable.of_discrete (f := fun p : Outcome g => (p.2, Z p)))
  have hR : IdentDistrib R Z ν (law h) := hUR.comp measurable_snd
  letI : FiniteRange (Prod.fst : Outcome g → Tri g) := ⟨Set.toFinite _⟩
  letI : FiniteRange (Prod.snd : Outcome g → V) := ⟨Set.toFinite _⟩
  letI : FiniteRange U := ⟨Set.toFinite _⟩
  letI : FiniteRange D := ⟨Set.toFinite _⟩
  letI : FiniteRange R := ⟨Set.toFinite _⟩
  letI : FiniteRange Z := ⟨Set.toFinite _⟩
  have eD := IdentDistrib.condEntropy_eq (X' := (Prod.snd : Outcome g → V))
    (Y' := (Prod.fst : Outcome g → Tri g)) (μ' := law h) hu hd measurable_snd measurable_fst hUD
  have eR := IdentDistrib.condEntropy_eq (X' := (Prod.snd : Outcome g → V))
    (Y' := Z) (μ' := law h) hu hr measurable_snd Measurable.of_discrete hUR
  refine ⟨eD.trans ((entropy_neighbor_given_triangle_eq h).trans eR.symm), ?_⟩
  refine eR.trans ((entropy_neighbor_given_root h).trans ?_)
  apply Finset.sum_congr rfl
  intro x _
  have hm := hR.measure_mem_eq (MeasurableSet.singleton x)
  change (law h).real (Z ⁻¹' {x}) * _ = ν.real (R ⁻¹' {x}) * _
  rw [Measure.real, Measure.real, hm]

end Rainbow.Sampling
