import Rainbow.TriangleCount
import Mathlib.Probability.Distributions.Uniform

/-! The uniform first draw and its blue-neighbor kernel in §2.1. -/

namespace Rainbow.Sampling

open Rainbow.Counting
open scoped Classical ENNReal

variable {V : Type u} {g : Graph V} [Fintype V]

/-- The vertex opposite the red edge of the unordered sampled triangle. -/
noncomputable def root (d : UnorderedTriangles g) : V :=
  ((rootedTriangleEquiv g).symm d).1

/-- Blue neighbors of a vertex, enumerated independently of the sampled triangle. -/
noncomputable def blueNeighbors (g : Graph V) (x : V) : Finset V :=
  Finset.univ.filter (fun y => g.color x y = some .blue)

private theorem neighbors_nonempty (d : UnorderedTriangles g) : (blueNeighbors g (root d)).Nonempty := by
  let r := (rootedTriangleEquiv g).symm d
  refine ⟨r.2.val.1, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2.property.1⟩

/-- The first draw has mass 1/T on every unordered rainbow triangle. -/
noncomputable def triangleLaw (positive : 0 < Nat.card (UnorderedTriangles g)) :
    PMF (UnorderedTriangles g) := by
  letI : Nonempty (UnorderedTriangles g) := (Nat.card_pos_iff.mp positive).1
  exact PMF.uniformOfFintype _

theorem triangleLaw_apply (positive : 0 < Nat.card (UnorderedTriangles g))
    (d : UnorderedTriangles g) : triangleLaw positive d = (Nat.card (UnorderedTriangles g) : ℝ≥0∞)⁻¹ := by
  simp [triangleLaw, Nat.card_eq_fintype_card]

/-- Given the first triangle, choose u uniformly from the blue neighbors of its root. -/
noncomputable def neighborLaw (d : UnorderedTriangles g) : PMF V :=
  PMF.uniformOfFinset (blueNeighbors g (root d)) (neighbors_nonempty d)

theorem neighborLaw_apply (d : UnorderedTriangles g) (v : V) :
    neighborLaw d v = if g.color (root d) v = some .blue then
      ((blueNeighbors g (root d)).card : ℝ≥0∞)⁻¹ else 0 := by
  simp [neighborLaw, blueNeighbors]

theorem neighborLaw_eq_of_root_eq {d d' : UnorderedTriangles g} (h : root d = root d') :
    neighborLaw d = neighborLaw d' := by
  ext v
  simp only [neighborLaw_apply, h]

/-- The joint law of the uniformly sampled triangle and its added vertex. -/
noncomputable def primaryLaw (positive : 0 < Nat.card (UnorderedTriangles g)) :
    PMF (UnorderedTriangles g × V) :=
  (triangleLaw positive).bind fun d => (neighborLaw d).map (Prod.mk d)

theorem primaryLaw_triangleMarginal (positive : 0 < Nat.card (UnorderedTriangles g)) :
    (primaryLaw positive).map Prod.fst = triangleLaw positive := by
  unfold primaryLaw
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  change (triangleLaw positive).bind (fun d => (neighborLaw d).map (Function.const V d)) = _
  simp [PMF.bind_pure]

theorem primaryLaw_apply (positive : 0 < Nat.card (UnorderedTriangles g))
    (d : UnorderedTriangles g) (v : V) :
    primaryLaw positive (d, v) = triangleLaw positive d * neighborLaw d v := by
  classical
  have tagged (a : UnorderedTriangles g) :
      ((neighborLaw a).map (Prod.mk a)) (d, v) = if a = d then neighborLaw a v else 0 := by
    by_cases h : a = d
    · subst a
      simp [PMF.map_apply]
    · simp [PMF.map_apply, Ne.symm h, h]
  simp only [primaryLaw, PMF.bind_apply, tagged, mul_ite, mul_zero]
  rw [tsum_eq_single d (fun a ha => by simp [ha])]
  simp

/-- Conditioning the joint law on a particular triangle gives exactly its
uniform blue-neighbor law. Every triangle has strictly positive finite mass. -/
theorem primaryLaw_conditional (positive : 0 < Nat.card (UnorderedTriangles g))
    (d : UnorderedTriangles g) (v : V) :
    primaryLaw positive (d, v) / triangleLaw positive d = neighborLaw d v := by
  rw [primaryLaw_apply, mul_comm]
  apply ENNReal.mul_div_cancel_right
  · simp [triangleLaw_apply]
  · simpa [triangleLaw_apply] using (Nat.ne_of_gt positive)

end Rainbow.Sampling
