import RedBlue.WindowTriangles
import RedBlue.Lemmas
import RedBlue.SectorBounds

namespace RedBlue.AngularWindow
open Finset ConvexHoles
open scoped Classical
noncomputable section

variable {R B : Finset Point} {c : Point} (W : AngularWindow (R∪B) c)

/-- The lower bound (2) applies to the actual geometric sector of each block. -/
theorem good_sector_count (dis : Disjoint R B) (gp : GeneralPosition (R∪B)) (cr : c∈R)
    {e : ℝ×ℝ} (g : Sweep.Good (W.angles R) (W.angles B) e) :
    2 * ((inRegion R (W.sector e.1 e.2)).card)^2 ≤ 9*(triangles R B (W.sector e.1 e.2)).card := by
  let C := W.sector e.1 e.2
  let rn := (inRegion R C).card
  let bn := (inRegion B C).card
  have red := W.sector_card (E:=R) subset_union_left e (W.angles_sub g.left_mem)
    (W.angles_sub g.right_mem) g.lt
  have blue := W.sector_card (E:=B) subset_union_right e (W.angles_sub g.left_mem)
    (W.angles_sub g.right_mem) g.lt
  simp only [if_pos cr] at red
  simp only [if_neg (Finset.disjoint_left.mp dis cr),add_zero] at blue
  change rn=_ at red
  change bn=_ at blue
  have pos : 0 < (Sweep.slice (W.angles R) e).card :=
    card_pos.mpr ⟨e.1,Sweep.mem_slice.mpr ⟨g.left_mem,le_rfl,g.lt.le⟩⟩
  have two : 2≤rn := by omega
  have hit : bn=(rn+2)/3 := by rw [red,blue,g.count]
  have br : bn≤rn := by omega
  have disc := lemma_two dis gp (W.convex e.1 e.2)
  change (bn : ℤ) * ((rn : ℤ) - bn) ≤ (triangles R B C).card at disc
  rw [←Int.natCast_sub br] at disc
  have natDisc : bn*(rn-bn) ≤ (triangles R B C).card := by exact_mod_cast disc
  exact (good_sector_product two hit).trans (Nat.mul_le_mul_left 9 natDisc)

/-- Equations (2) and (3) summed over the sectors. Their triangle families
are disjoint, even though every sector contains the red apex. -/
theorem cover_square (dis : Disjoint R B) (gp : GeneralPosition (R∪B)) (cr : c∈R)
    (cover : Sweep.Cover (W.angles R) (W.angles B))
    (half : R.card ≤ 2*(W.angles R).card+1) (two : 2≤(W.angles R).card) :
    R.card^2 ≤ 72*cover.blocks.card*(triangles R B Set.univ).card := by
  let reds (e : ℝ×ℝ) := (inRegion R (W.sector e.1 e.2)).card
  let T (e : ℝ×ℝ) := triangles R B (W.sector e.1 e.2)
  have blocks : 0<cover.blocks.card := by
    by_contra! no
    have emp : cover.blocks=∅ := card_eq_zero.mp (by omega)
    have cv := cover.covers
    rw [emp,sum_empty] at cv
    omega
  have sumRed : ∑ e∈cover.blocks, reds e =
      (∑ e∈cover.blocks, (Sweep.slice (W.angles R) e).card) + cover.blocks.card := by
    calc _ = ∑ e∈cover.blocks, ((Sweep.slice (W.angles R) e).card+1) := by
           apply sum_congr rfl
           intro e he
           have g := cover.good e he
           simpa [reds,cr] using W.sector_card (E:=R) subset_union_left e (W.angles_sub g.left_mem)
             (W.angles_sub g.right_mem) g.lt
         _ = _ := by simp [sum_add_distrib]
  apply sector_sum_bound (s:=cover.blocks) reds (fun e => (T e).card)
  · rw [sumRed]
    have := cover.covers
    omega
  · exact fun i hi => W.good_sector_count dis gp cr (cover.good i hi)
  · have apart : (cover.blocks : Set _).PairwiseDisjoint T := by
      intro e he f hf ne
      exact W.block_triangles_disjoint (cover.good e he) (cover.good f hf) (cover.apart e he f hf ne)
    rw [←card_biUnion apart]
    exact card_le_card (biUnion_subset.mpr (fun e _ => triangles_mono R B (Set.subset_univ _)))

end
end RedBlue.AngularWindow
