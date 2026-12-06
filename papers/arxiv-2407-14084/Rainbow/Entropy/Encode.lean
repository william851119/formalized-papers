import Rainbow.Triangles
import PFR.ForMathlib.Entropy.Basic

/-! Section 2.2, equation (2.2), on every law supported on the valid sample tuples. -/

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory

namespace Rainbow.Entropy

universe u
variable {V : Type u} {g : Graph V}

abbrev Sample (g : Graph V) := (x : V) × Source g x

/-- The observed vertices and unordered second triangle in the domain of (2.2). -/
def input {x : V} (s : Source g x) : V × V × V × Set V :=
  (s.x1, s.x2, s.y, vertices s.z s.z1 s.z2)

/-- The three encoded vertices and unordered red edge in the range of (2.2). -/
def output {x : V} (t : Target g x) : V × V × V × Set V :=
  (t.a, t.b1, t.b2, t.edge)

/-- Root and observed input together recover all six support coordinates. -/
theorem input_joint_injective (g : Graph V) :
    Injective (fun p : Sample g => (input p.2, p.1)) := by
  rintro ⟨x, ⟨a, b, y, z, c, d, h₁, h₂, h₃, h₄⟩⟩
    ⟨x', ⟨a', b', y', z', c', d', h₁', h₂', h₃', h₄'⟩⟩ h
  change ((a, b, y, vertices z c d), x) = ((a', b', y', vertices z' c' d'), x') at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, hset⟩, rfl⟩ := h
  obtain ⟨i, j, k, _, _, unique⟩ := exists_unique_orientation (ordered_isRainbow h₂)
  obtain ⟨rfl, rfl, rfl⟩ := unique z c d rfl h₂
  obtain ⟨rfl, rfl, rfl⟩ := unique z' c' d' hset h₂'
  rfl

private theorem output_injective {x : V} :
    Injective (output (g := g) (x := x)) := by
  rintro ⟨a, b, c, e, _, _, _, _⟩ ⟨a', b', c', e', _, _, _, _⟩ h
  change (a, b, c, e) = (a', b', c', e') at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem output_joint_injective (g : Graph V) :
    Injective (fun p : Sample g => (output (encode p.2), p.1)) := by
  rintro ⟨x, s⟩ ⟨x', t⟩ h
  have hx : x = x' := congrArg Prod.snd h
  subst x'
  have he : output (encode s) = output (encode t) := congrArg Prod.fst h
  exact congrArg (Sigma.mk x) (encode_injective (output_injective he))

instance sampleMeasurable (g : Graph V) : MeasurableSpace (Sample g) := ⊤
instance sampleDiscrete (g : Graph V) : DiscreteMeasurableSpace (Sample g) := ⟨fun _ => trivial⟩
instance sampleFinite [Finite V] (g : Graph V) : Finite (Sample g) := by
  classical exact Finite.of_injective _ (input_joint_injective g)

/-- Theorem 1.1 proof, equation (2.2). In the left tuple Δ′ is the unordered
vertex set, and in the right tuple Lᵣ is the unordered edge. The identity
holds for any probability law on valid tuples, including the sampled law. -/
theorem sampled_condEntropy_encode
    [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Graph V) (s : Ω → Sample g) (hs : Measurable s) :
    H[(fun ω => ((s ω).2.x1, (s ω).2.x2, (s ω).2.y,
        (vertices (s ω).2.z (s ω).2.z1 (s ω).2.z2 : Set V))) | (fun ω => (s ω).1) ; μ] =
    H[(fun ω => let t := encode (s ω).2; (t.a, t.b1, t.b2, (t.edge : Set V))) |
        (fun ω => (s ω).1) ; μ] := by
  classical
  let A := fun ω => input (s ω).2
  let B := fun ω => output (encode (s ω).2)
  let X := fun ω => (s ω).1
  have hA : Measurable A := (Measurable.of_discrete (f := fun p : Sample g => input p.2)).comp hs
  have hB : Measurable B := (Measurable.of_discrete (f := fun p : Sample g => output (encode p.2))).comp hs
  have hX : Measurable X := (Measurable.of_discrete (f := fun p : Sample g => p.1)).comp hs
  change H[A | X ; μ] = H[B | X ; μ]
  rw [chain_rule'' μ hA hX, chain_rule'' μ hB hX]
  apply congrArg (fun z : ℝ => z - H[X ; μ])
  exact (entropy_comp_of_injective μ hs _ (input_joint_injective g)).trans
    (entropy_comp_of_injective μ hs _ (output_joint_injective g)).symm

/-- Equation (2.2) in the paper's units of bits. PFR measures entropy with the
natural logarithm, so each side is divided by the natural logarithm of two. -/
theorem entropyPair [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Graph V) (s : Ω → Sample g) (hs : Measurable s) :
    H[(fun ω => input (s ω).2) | (fun ω => (s ω).1) ; μ] / Real.log 2 =
    H[(fun ω => output (encode (s ω).2)) | (fun ω => (s ω).1) ; μ] / Real.log 2 :=
  congrArg (fun h : ℝ => h / Real.log 2) (sampled_condEntropy_encode μ g s hs)

end Rainbow.Entropy
