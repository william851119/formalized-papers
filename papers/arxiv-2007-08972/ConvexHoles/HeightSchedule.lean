import ConvexHoles.BinaryHeight
import ConvexHoles.CoordinateChart
import ConvexHoles.SeparatedHalves

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section
variable {d m : ℕ}

private def nextWeight (d : ℕ) (Q : Finset (Space (d+1)) × ℝ) : ℝ :=
  max (farHeight Q.1 Q.1 (axis d)) (2*Q.2+1)

def heightStage (G : Finset (Space d)) (seed : ℝ) : ℕ → Finset (Space (d+1)) × ℝ
  | 0 => (G.image (fun x => appendHeight x 0),max 0 seed)
  | k+1 =>
    let s := heightStage G seed k
    let t := nextWeight d s
    (s.1∪shifted s.1 (t • axis d),s.2+t)

def coordinateWeight (G : Finset (Space d)) (seed : ℝ) (k : ℕ) : ℝ :=
  nextWeight d (heightStage G seed k)

theorem heightStage_sum (G : Finset (Space d)) (seed : ℝ) (k : ℕ) :
    (heightStage G seed k).2=max 0 seed+∑ j∈range k,coordinateWeight G seed j := by
  induction k with
  | zero => simp [heightStage]
  | succ k ih =>
    change (heightStage G seed k).2+coordinateWeight G seed k=_
    rw [ih,sum_range_succ,add_assoc]

theorem stage_nonnegative (G : Finset (Space d)) (seed : ℝ) (k : ℕ) :
    0≤(heightStage G seed k).2 := by
  induction k with
  | zero => exact le_max_left ..
  | succ k ih =>
    change 0≤(heightStage G seed k).2+nextWeight d (heightStage G seed k)
    have := le_max_right (farHeight (heightStage G seed k).1 (heightStage G seed k).1 (axis d)) (2*(heightStage G seed k).2+1)
    unfold nextWeight
    linarith

theorem coordinateWeight_super (G : Finset (Space d)) (seed : ℝ) (k : ℕ) :
    (∑ j∈range k,coordinateWeight G seed j)<coordinateWeight G seed k := by
  have lb := le_max_right (farHeight (heightStage G seed k).1 (heightStage G seed k).1 (axis d)) (2*(heightStage G seed k).2+1)
  have st := stage_nonnegative G seed k
  have sum := heightStage_sum G seed k
  have base := le_max_left 0 seed
  unfold coordinateWeight nextWeight at ⊢
  change (∑ j∈range k,coordinateWeight G seed j)<_
  linarith

theorem stage_contains (G : Finset (Space d)) (seed : ℝ) {v : Space d} (hv : v∈G) (k x : ℕ) :
    appendHeight v (bitHeight (coordinateWeight G seed) k x)∈(heightStage G seed k).1 := by
  induction k with
  | zero => exact mem_image.mpr ⟨v,hv,rfl⟩
  | succ k ih =>
    change _∈(heightStage G seed k).1∪shifted _ (coordinateWeight G seed k • axis d)
    rw [bitHeight_succ]
    cases h : x.testBit k
    · simpa using Finset.mem_union_left (shifted (heightStage G seed k).1 (coordinateWeight G seed k • axis d)) ih
    · simp only [if_true]
      rw [appendHeight_add_axis]
      apply Finset.mem_union_right
      simpa only [mem_shifted_iff,add_sub_cancel_right] using ih

def prefixHalf (G : Finset (Space d)) (seed : ℝ) (m : ℕ) (p : Prefix) (b : Bool) : Finset (Space (d+1)) :=
  let k := m-(p.len+1)
  let w := coordinateWeight G seed
  shifted (heightStage G seed k).1 ((prefixOffset w m p+(if b then w k else 0)) • axis d)

theorem prefixHalf_mem (G : Finset (Space d)) (seed : ℝ) {v : Space d} (hv : v∈G) {p : Prefix}
    {b : Bool} {x : BinaryWord m} (hx : (p.child b).Matches x) :
    appendHeight v (bitHeight (coordinateWeight G seed) m x.val)∈prefixHalf G seed m p b := by
  let k := m-(p.len+1)
  let w := coordinateWeight G seed
  have eq : bitHeight w m x.val=bitHeight w k x.val+(prefixOffset w m p+(if b then w k else 0)) := by
    rw [bitHeight_child hx]
    abel
  change appendHeight v (bitHeight w m x.val)∈shifted _ _
  rw [eq,appendHeight_add_axis]
  simpa only [w,k,mem_shifted_iff,add_sub_cancel_right] using stage_contains G seed hv k x.val

theorem prefixHalves_separated (G : Finset (Space d)) (seed : ℝ) (m : ℕ) (p : Prefix) (b : Bool) :
    Separated (prefixHalf G seed m p b) (prefixHalf G seed m p (!b)) (signedAxis d (!b)) := by
  let k := m-(p.len+1)
  let Q := (heightStage G seed k).1
  let w := coordinateWeight G seed
  let c := prefixOffset w m p
  have ht : farHeight Q Q (axis d)≤w k := le_max_left ..
  obtain ⟨pos,neg⟩ := farHeight_spec Q Q (axis d) ht
  cases b
  · change Separated (shifted Q ((c+0) • axis d)) (shifted Q ((c+w k) • axis d)) (axis d)
    have h := (separated_of_height Q (axis d) pos).shift (c • axis d)
    simpa only [shifted_twice,add_smul,add_zero,add_comm] using h
  · change Separated (shifted Q ((c+w k) • axis d)) (shifted Q ((c+0) • axis d)) (-axis d)
    have h := (separated_of_height Q (-axis d) neg).shift ((c+w k) • axis d)
    rw [shifted_twice,smul_neg,add_smul,show -(w k • axis d)+(c • axis d+w k • axis d)=c • axis d by abel] at h
    simpa only [add_zero,add_smul] using h

end
end ConvexHoles
