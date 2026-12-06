import Rainbow.Entropy.Variables
import Rainbow.Membership
import PFR.ForMathlib.Entropy.Basic

/-! Section 2.1. Resample independently over the same *unordered* blue edge. -/

namespace Rainbow.Sampling

open Rainbow.Counting MeasureTheory ProbabilityTheory Function
open scoped Classical ProbabilityTheory

universe u
variable {V : Type u} {g : Graph V} [Fintype V]

abbrev Primary (g : Graph V) := UnorderedTriangles g × V

/-- The conditioning variable forgets the orientation from the root to its neighbor. -/
noncomputable def sampledEdge (s : Primary g) : Set V := endpoints (root s.1) s.2

def matchesBlue (s : Primary g) (e : Set V) : Prop :=
  g.color (root s.1) s.2 = some .blue ∧ e = sampledEdge s

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem primary_matchesBlue (positive : 0 < Nat.card (UnorderedTriangles g)) :
    ∀ᵐ s ∂(primaryLaw positive).toMeasure, matchesBlue s (sampledEdge s) := by
  classical
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  apply Set.disjoint_left.mpr
  rintro ⟨d, v⟩ hin hbad
  apply hbad
  refine ⟨?_, rfl⟩
  by_contra h
  exact (PMF.mem_support_iff _ _).mp hin (by simp [primaryLaw_apply, neighborLaw_apply, h])

set_option maxHeartbeats 800000 in
/-- Both draws have the original joint law together with the sampled blue edge.
Given that edge, their triangles are independent and have the same conditional
entropy as the primary triangle. Every outcome satisfies the required incidence. -/
theorem resampled_copies (positive : 0 < Nat.card (UnorderedTriangles g)) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (s t : Ω → Primary g) (e : Ω → Set V) (ν : Measure Ω),
      IsProbabilityMeasure ν ∧ Measurable s ∧ Measurable t ∧ Measurable e ∧
      CondIndepFun s t e ν ∧ CondIndepFun (Prod.fst ∘ s) (Prod.fst ∘ t) e ν ∧
      IdentDistrib (fun ω => (s ω, e ω)) (fun a => (a, sampledEdge a)) ν (primaryLaw positive).toMeasure ∧
      IdentDistrib (fun ω => (t ω, e ω)) (fun a => (a, sampledEdge a)) ν (primaryLaw positive).toMeasure ∧
      (∀ l, IdentDistrib (fun w => ((s w).1.val : Set V)) (fun w => ((t w).1.val : Set V))
        (ν[|e ← l]) (ν[|e ← l])) ∧
      (∀ ω, matchesBlue (s ω) (e ω) ∧ matchesBlue (t ω) (e ω)) ∧
      (∀ ω, root (t ω).1 = root (s ω).1 ∨ root (t ω).1 = (s ω).2) ∧
      H[Prod.fst ∘ s | e ; ν] = H[(Prod.fst : Primary g → _) | sampledEdge ; (primaryLaw positive).toMeasure] ∧
      H[Prod.fst ∘ s | e ; ν] = H[Prod.fst ∘ t | e ; ν] ∧
      H[Prod.fst ∘ s | e ; ν] / Real.log 2 = H[Prod.fst ∘ t | e ; ν] / Real.log 2 := by
  classical
  let μ := (primaryLaw positive).toMeasure
  have hedge : Measurable (sampledEdge (g := g)) := .of_discrete
  obtain ⟨Ω, mΩ, s, t, e, ν, hν, hs, ht, he, hi, h₁, h₂, h₁s, h₂s⟩ :=
    condIndep_copies' (id : Primary g → _) sampledEdge measurable_id hedge μ matchesBlue
      Measurable.of_discrete (primary_matchesBlue positive)
  letI := mΩ
  letI := hν
  have project : Measurable (fun p : Primary g × Set V => (p.1.1, p.2)) := .of_discrete
  have tri₁ : IdentDistrib (fun w => ((s w).1, e w)) (fun a => (a.1, sampledEdge a)) ν μ := h₁.comp project
  have tri₂ : IdentDistrib (fun w => ((t w).1, e w)) (fun a => (a.1, sampledEdge a)) ν μ := h₂.comp project
  have forget : Measurable (fun a : UnorderedTriangles g × Set V => ((a.1.val : Set V), a.2)) := .of_discrete
  have entropy₁ : H[Prod.fst ∘ s | e ; ν] = H[(Prod.fst : Primary g → _) | sampledEdge ; μ] :=
    IdentDistrib.condEntropy_eq (X := fun w => (s w).1) (Y := e)
      (X' := fun p : Primary g => (p.1 : UnorderedTriangles g))
      (Y' := sampledEdge (g := g)) (measurable_fst.comp hs) he measurable_fst hedge tri₁
  have entropy₂ : H[Prod.fst ∘ t | e ; ν] = H[(Prod.fst : Primary g → _) | sampledEdge ; μ] :=
    IdentDistrib.condEntropy_eq (X := fun w => (t w).1) (Y := e)
      (X' := fun p : Primary g => (p.1 : UnorderedTriangles g))
      (Y' := sampledEdge (g := g)) (measurable_fst.comp ht) he measurable_fst hedge tri₂
  exact ⟨Ω, mΩ, s, t, e, ν, hν, hs, ht, he, hi,
    hi.mono (fun _ hind => hind.comp measurable_fst measurable_fst), h₁, h₂,
    fun l => IdentDistrib.cond (f := fun w => ((s w).1.val : Set V)) (g := fun w => ((t w).1.val : Set V))
      (f' := e) (g' := e) (s := {l}) (μ := ν) (ν := ν) (MeasurableSet.singleton l) he he
      ((tri₁.trans tri₂.symm).comp forget),
    fun w => ⟨h₁s w, h₂s w⟩,
    fun w => resample_anchor ((h₂s w).2.symm.trans (h₁s w).2),
    entropy₁, entropy₁.trans entropy₂.symm,
    congrArg (fun h : ℝ => h / Real.log 2) (entropy₁.trans entropy₂.symm)⟩

open Rainbow.Entropy

private abbrev Compatible (g : Graph V) :=
  {p : Primary g × Primary g //
    g.color (root p.1.1) p.1.2 = some .blue ∧
    (root p.2.1 = root p.1.1 ∨ root p.2.1 = p.1.2)}

private noncomputable def assemble (p : Compatible g) : Sample g :=
  let a := (rootedTriangleEquiv g).symm p.1.1.1
  let b := (rootedTriangleEquiv g).symm p.1.2.1
  ⟨a.1, ⟨a.2.1.1, a.2.1.2, p.1.1.2, b.1, b.2.1.1, b.2.1.2,
    a.2.property, b.2.property, p.property.1, p.property.2⟩⟩

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem first_assembled (p : Compatible g) : firstTriangle (assemble p) = p.1.1.1 :=
  (rootedTriangleEquiv g).apply_symm_apply _

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem second_assembled (p : Compatible g) : secondTriangle (assemble p) = p.1.2.1 :=
  (rootedTriangleEquiv g).apply_symm_apply _

/-- The entire experiment on actual source tuples. The primary law and equality
of the two joint triangle/edge laws specify the resampling law; the conditional
independence assertion specifies how the two draws are coupled. -/
theorem source_experiment (positive : 0 < Nat.card (UnorderedTriangles g)) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (p : Ω → Sample g), Measurable p ∧
      IdentDistrib (fun w => (firstTriangle (p w), (p w).2.y)) id ν (primaryLaw positive).toMeasure ∧
      IdentDistrib (fun w => (secondTriangle (p w), blueEdge (p w)))
        (fun w => (firstTriangle (p w), blueEdge (p w))) ν ν ∧
      CondIndepFun (firstTriangle ∘ p) (secondTriangle ∘ p) (blueEdge ∘ p) ν := by
  classical
  obtain ⟨Ω, mΩ, s, t, e, ν, hν, hs, ht, he, _, hind, h₁, h₂, _, supported, anchored, _⟩ :=
    resampled_copies positive
  letI := mΩ
  letI := hν
  let pair (w : Ω) : Compatible g := ⟨(s w, t w), (supported w).1.1, anchored w⟩
  have hpair : Measurable pair := (hs.prodMk ht).subtype_mk
  let p := assemble ∘ pair
  have hp : Measurable p := (Measurable.of_discrete (f := assemble (g := g))).comp hpair
  have hf : firstTriangle ∘ p = Prod.fst ∘ s := funext (fun w => first_assembled (pair w))
  have ht' : secondTriangle ∘ p = Prod.fst ∘ t := funext (fun w => second_assembled (pair w))
  have he' : blueEdge ∘ p = e := funext (fun w => (supported w).1.2.symm)
  have hdraw : (fun w => (firstTriangle (p w), (p w).2.y)) = s := by
    funext w
    exact Prod.ext (congrFun hf w) rfl
  refine ⟨Ω, mΩ, ν, hν, p, hp, ?_, ?_, ?_⟩
  · rw [hdraw]
    exact h₁.comp (measurable_fst : Measurable (Prod.fst : Primary g × Set V → _))
  · change IdentDistrib (fun w => ((secondTriangle ∘ p) w, (blueEdge ∘ p) w))
        (fun w => ((firstTriangle ∘ p) w, (blueEdge ∘ p) w)) ν ν
    rw [hf, ht', he']
    exact (h₂.trans h₁.symm).comp (Measurable.of_discrete
      (f := fun a : Primary g × Set V => (a.1.1, a.2)))
  · rwa [hf, ht', he']

end Rainbow.Sampling
