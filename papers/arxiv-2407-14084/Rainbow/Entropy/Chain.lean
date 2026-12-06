import Rainbow.Entropy.Variables

/-! Source §§2.1–2.2. All unscaled entropies below are in nats. -/

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory

namespace Rainbow.Entropy

variable {V : Type u} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
variable {Ω : Type v} [MeasurableSpace Ω] {g : Graph V}

private def tripleEdge (p : (Counting.UnorderedTriangles g × V) × Counting.UnorderedTriangles g) :=
  ((p.1.1, p.2), (endpoints (Sampling.root p.1.1) p.1.2 : Set V))

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem tripleEdge_injective : Injective (tripleEdge (g := g)) := by
  rintro ⟨⟨a,u⟩,c⟩ ⟨⟨d,v⟩,f⟩ h
  have h₁ := congrArg (fun z => (z.1.1,z.2)) h
  have h₂ := congrArg (fun z => z.1.2) h
  have huv : (a,u) = (d,v) := triangle_edge_injective h₁
  exact Prod.ext huv h₂

/-- Two chain-rule expressions for H(Δ,u). Given Δ, the unordered blue edge
determines its added endpoint, including when that endpoint belongs to Δ. -/
theorem joint_chain (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → Sample g)
    (hs : Measurable s) :
    let D := firstTriangle ∘ s
    let U := fun w => (s w).2.y
    let L := blueEdge ∘ s
    H[⟨D, U⟩ ; μ] = H[L ; μ] + H[D | L ; μ] ∧
    H[⟨D, U⟩ ; μ] = H[D ; μ] + H[U | D ; μ] := by
  dsimp only
  let D := firstTriangle ∘ s
  let U := fun w => (s w).2.y
  let L := blueEdge ∘ s
  have hD : Measurable D := Measurable.of_discrete.comp hs
  have hU : Measurable U := (Measurable.of_discrete (f := fun p : Sample g => p.2.y)).comp hs
  have hL : Measurable L := Measurable.of_discrete.comp hs
  have he : H[⟨D, L⟩ ; μ] = H[⟨D, U⟩ ; μ] := by
    convert entropy_comp_of_injective μ (hD.prodMk hU) _ (triangle_edge_injective (g := g)) using 1
    congr 1
    funext w
    simp [D, L, U, Function.comp_def, blueEdge, first_root]
  exact ⟨he.symm.trans (chain_rule μ hD hL), chain_rule' μ hD hU⟩

/-- Both equalities of (2.1) for samples having the resampling and neighbor
laws proved in §2.1. The final source proof supplies all three inputs. -/
theorem equation_2_1_of_laws (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → Sample g)
    (hs : Measurable s) :
    let D := firstTriangle ∘ s
    let D' := secondTriangle ∘ s
    let U := fun w => (s w).2.y
    let X := fun w => (s w).1
    let L := blueEdge ∘ s
    CondIndepFun D D' L μ →
    IdentDistrib (⟨D', L⟩) (⟨D, L⟩) μ μ →
    H[U | D ; μ] = H[U | X ; μ] →
    2 * H[D ; μ] = H[⟨D,D'⟩ | L ; μ] + 2 * H[L ; μ] - 2 * H[U | X ; μ] ∧
    2 * H[D ; μ] = H[⟨⟨D,U⟩,D'⟩ ; μ] + H[L ; μ] - 2 * H[U | X ; μ] := by
  intro D D' U X L indep law hu
  have hD : Measurable D := Measurable.of_discrete.comp hs
  have hD' : Measurable D' := Measurable.of_discrete.comp hs
  have hU : Measurable U := (Measurable.of_discrete (f := fun p : Sample g => p.2.y)).comp hs
  have hL : Measurable L := Measurable.of_discrete.comp hs
  obtain ⟨one,two⟩ := joint_chain μ s hs
  change H[⟨D,U⟩ ; μ] = H[L ; μ] + H[D | L ; μ] at one
  change H[⟨D,U⟩ ; μ] = H[D ; μ] + H[U | D ; μ] at two
  have copyEnt := law.entropy_congr
  have flip := entropy_assoc hD hD' hL μ
  have split := ent_of_cond_indep μ hD hD' hL indep
  have joint := chain_rule μ (hD.prodMk hD') hL
  have first := chain_rule μ hD hL
  have recode : H[⟨⟨D,D'⟩,L⟩ ; μ] = H[⟨⟨D,U⟩,D'⟩ ; μ] := by
    convert entropy_comp_of_injective μ ((hD.prodMk hU).prodMk hD') _
      (tripleEdge_injective (g := g)) using 1
    congr 1
    funext w
    simp [tripleEdge, D, D', U, L, Function.comp_def, blueEdge, first_root]
  constructor <;> linarith

private def trianglesAndNeighbor (p : Sample g) :=
  ((firstTriangle p, p.2.y), secondTriangle p)

omit [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
private theorem trianglesAndNeighbor_injective : Injective (trianglesAndNeighbor (g := g)) := by
  intro p q h
  have hD : firstTriangle p = firstTriangle q := congrArg (fun z => z.1.1) h
  have hU : p.2.y = q.2.y := congrArg (fun z => z.1.2) h
  have hP : vertices p.2.z p.2.z1 p.2.z2 = vertices q.2.z q.2.z1 q.2.z2 :=
    congrArg (fun z => z.2.val) h
  have order (s : Sample g) : (Counting.rootedTriangleEquiv g).symm (firstTriangle s) =
      ⟨s.1, ⟨(s.2.x1,s.2.x2), s.2.first⟩⟩ := by
    apply (Counting.rootedTriangleEquiv g).injective
    rw [Equiv.apply_symm_apply]
    rfl
  have same := congrArg (Counting.rootedTriangleEquiv g).symm hD
  rw [order, order] at same
  have hX := congrArg Sigma.fst same
  have hAB := congrArg (fun z => z.2.val) same
  change (p.2.x1,p.2.x2) = (q.2.x1,q.2.x2) at hAB
  apply input_joint_injective g
  change ((p.2.x1,p.2.x2,p.2.y,vertices p.2.z p.2.z1 p.2.z2),p.1) =
    ((q.2.x1,q.2.x2,q.2.y,vertices q.2.z q.2.z1 q.2.z2),q.1)
  simp only [Prod.mk.injEq] at hAB ⊢
  exact ⟨⟨hAB.1,hAB.2,hU,hP⟩,hX⟩

/-- Splitting off the root in the joint entropy of the two triangles and u
leaves the first two non-root coordinates, u, and the unordered copy Δ′. -/
theorem entropy_split_root (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → Sample g)
    (hs : Measurable s) :
    H[(fun w => ((firstTriangle (s w), (s w).2.y), secondTriangle (s w))) ; μ] =
      H[(fun w => input (s w).2) | (fun w => (s w).1) ; μ] + H[(fun w => (s w).1) ; μ] := by
  have h₁ := entropy_comp_of_injective μ hs _ (trianglesAndNeighbor_injective (g := g))
  have h₂ := entropy_comp_of_injective μ hs _ (input_joint_injective g)
  have hi : Measurable (fun w => input (s w).2) :=
    (Measurable.of_discrete (f := fun p : Sample g => input p.2)).comp hs
  have hx : Measurable (fun w => (s w).1) := (Measurable.of_discrete (f := fun p : Sample g => p.1)).comp hs
  change H[trianglesAndNeighbor ∘ s ; μ] = _
  rw [h₁, ← h₂]
  exact (chain_rule μ hi hx).trans (add_comm _ _)

/-- The entropy expression following (2.2) lists vᵦ before v_g.
Permuting these coordinates preserves the conditional entropy. -/
theorem swap_input_entropy (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Ω → Sample g)
    (hs : Measurable s) :
    H[(fun w => ((s w).2.x2,(s w).2.x1,(s w).2.y,
      (vertices (s w).2.z (s w).2.z1 (s w).2.z2 : Set V))) | (fun w => (s w).1) ; μ] =
      H[(fun w => input (s w).2) | (fun w => (s w).1) ; μ] := by
  let swapTwo (p : V × V × V × Set V) := (p.2.1,p.1,p.2.2)
  have hinj : Injective swapTwo := (show LeftInverse swapTwo swapTwo from fun _ => rfl).injective
  have hi : Measurable (fun w => input (s w).2) :=
    (Measurable.of_discrete (f := fun p : Sample g => input p.2)).comp hs
  exact condEntropy_comp_of_injective μ hi swapTwo hinj

end Rainbow.Entropy
