import RedBlue.HalfplaneScan
import RedBlue.Aggregation
import RedBlue.SweepReflect
import RedBlue.SectorsSweep
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RedBlue
open Finset ConvexHoles
open scoped Classical
noncomputable section

/-- The explicit bound at the end of Section 2. The two scan directions
give the same estimate at a red point minimizing the number of blue sectors. -/
theorem theorem_one_explicit {R B : Finset Point} (dis : Disjoint R B)
    (gp : GeneralPosition (R∪B)) (balance : R.card≤B.card) (five : 5≤R.card) :
    (R.card : ℝ) * Real.sqrt R.card ≤ 72 * (triangles R B Set.univ).card := by
  have red : R.Nonempty := card_pos.mp (by omega)
  apply theorem_one_arithmetic R.card (minBlueSectors gp red) (triangles R B Set.univ).card
  · simpa only [Nat.mul_comm 2] using lemma_three dis gp red
  intro _
  obtain ⟨c,cr,minimal⟩ := minBlueSectors_attained gp red
  obtain ⟨t,tl,th,two,half,many⟩ := balanced_window dis gp balance cr five
  let W := windowOfCut (R∪B) c gp (mem_union_left B cr) t tl th
  change 2 ≤ (W.angles R).card at two
  change R.card ≤ 2*(W.angles R).card+1 at half
  change (W.angles R).card ≤ (W.angles B).card at many
  have finish (U : AngularWindow (R∪B) c) (cover : Sweep.Cover (U.angles R) (U.angles B))
      (sz : (U.angles R).card=(W.angles R).card)
      (blocks : cover.blocks.card ≤ blueSectorCount gp c cr) :
      R.card^2 ≤ 72*minBlueSectors gp red*(triangles R B Set.univ).card := by
    apply (U.cover_square dis gp cr cover (sz ▸ half) (sz ▸ two)).trans
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left _ (blocks.trans_eq minimal)
  rcases Sweep.balanced_sweep_real _ _ (W.angles_disjoint dis) two many with front|reverse
  · obtain ⟨forward⟩ := front
    exact finish W forward rfl (forward_blocks_le gp dis cr tl th forward)
  · rw [← W.reverse_angles R,← W.reverse_angles B] at reverse
    obtain ⟨cover⟩ := reverse
    have size : (W.reverse.angles R).card=(W.angles R).card := by
      rw [W.reverse_angles,card_image_of_injective _ neg_injective]
    exact finish W.reverse cover size (reverse_blocks_le gp dis cr tl th cover)

/-- Theorem 1, uniformly in the number of blue points m ≥ n. -/
theorem theorem_one : ∃ k : ℝ, 0<k ∧ ∃ N : ℕ, ∀ R B : Finset Point,
    Disjoint R B → GeneralPosition (R∪B) → N ≤ R.card → R.card ≤ B.card →
      k * (R.card : ℝ) ^ (3/2 : ℝ) ≤ (triangles R B Set.univ).card := by
  refine ⟨1/72,by norm_num,5,?_⟩
  intro R B dis gp five balance
  have explicit := theorem_one_explicit dis gp balance five
  have pos : 0 < (R.card : ℝ) := by exact_mod_cast (show 0<R.card by omega)
  rw [show (3/2 : ℝ)=1+1/2 by norm_num,Real.rpow_add pos,Real.rpow_one,← Real.sqrt_eq_rpow]
  linarith

end
end RedBlue
