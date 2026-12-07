import ConvexHoles.ChartHole.GridData
import ConvexHoles.ChartHole.HeightTree

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

def chartBox (d m k : ℕ) : Finset (Space (k+1)) := univ.image (chartStage d m k).1

def chartRange (d m j : ℕ) : Finset ℝ := univ.image (ordinate d m j)

theorem chartStage_apply {d m k : ℕ} (hk : k≤d) (x : BinaryPoint (d+1) m) (i : Fin (k+1)) :
    (chartStage d m k).1 x i = ordinate d m i.val (x (Fin.castLE (Nat.succ_le_succ hk) i)) := by
  induction k with
  | zero =>
    have eq : i=0 := Fin.ext (by have := i.isLt; change i.val=0; omega)
    subst i
    exact realFirst_apply ..
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change appendHeight _ _ (Fin.last _) = _
      rw [appendHeight_last]
      have e : stageIndex d (k+1) = Fin.castLE (Nat.succ_le_succ hk) (Fin.last _) :=
        Fin.ext (min_eq_left hk)
      change bitHeight _ _ (x (stageIndex d (k+1))).val = _
      rw [e]
      rfl
    · change appendHeight _ _ j.castSucc = _
      rw [appendHeight_castSucc]
      exact ih (by omega) j

theorem chartBox_iff {d m k : ℕ} (hk : k≤d) (p : Space (k+1)) :
    p∈chartBox d m k ↔ ∀ i : Fin (k+1), p i ∈ chartRange d m i.val := by
  constructor
  · intro h i
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    rw [chartStage_apply hk]
    exact mem_image_of_mem _ (mem_univ _)
  · intro h
    choose f _ eq using fun i => mem_image.mp (h i)
    let x : BinaryPoint (d+1) m := fun j => if v : j.val<k+1 then f ⟨j.val,v⟩ else 0
    apply mem_image.mpr ⟨x,mem_univ _,?_⟩
    ext i
    rw [chartStage_apply hk]
    have ii : i.val≤k := Nat.le_of_lt_succ i.isLt
    simpa [x,ii] using eq i

theorem chartRange_three (d m j : ℕ) (hm : 2≤m) :
    ∃ a ∈ chartRange d m j, ∃ b ∈ chartRange d m j, ∃ c ∈ chartRange d m j, a<b ∧ b<c := by
  have bound : 4 ≤ 2^m := (Nat.pow_le_pow_right (by decide) hm : 2^2 ≤ 2^m)
  let b : BinaryWord m := ⟨1,by omega⟩
  let c : BinaryWord m := ⟨2,by omega⟩
  let f := ordinate d m j
  have mem (w : BinaryWord m) : f w ∈ chartRange d m j := mem_image_of_mem _ (mem_univ _)
  exact ⟨f 0,mem _,f b,mem _,f c,mem _,(ordinate_strictMono d m j) (show (0 : BinaryWord m)<b from Nat.zero_lt_one),
    (ordinate_strictMono d m j) (show b<c from Nat.lt_succ_self 1)⟩

def chartWord (d m k : ℕ) (u : Space (k+1)) : BinaryWord m :=
  Function.invFun (ordinate d m k) (u (Fin.last k))

theorem chartWord_eq {d m k : ℕ} (hk : k≤d) (x : BinaryPoint (d+1) m) :
    chartWord d m k ((chartStage d m k).1 x) = x (Fin.castLE (Nat.succ_le_succ hk) (Fin.last k)) := by
  dsimp only [chartWord]
  rw [chartStage_apply hk]
  exact Function.leftInverse_invFun (ordinate_strictMono d m k).injective _

theorem chartHeight_eq {d m k : ℕ} (hk : k≤d) {u : Space (k+1)} (h : u∈chartBox d m k) :
    u (Fin.last k) = ordinate d m k (chartWord d m k u) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  rw [chartWord_eq hk]
  exact chartStage_apply hk _ _

theorem chart_drop_box {d m k : ℕ} {x : Space ((k+1)+1)} (h : x∈chartBox d m (k+1)) :
    dropHeight (k+1) x ∈ chartBox d m k := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  change dropHeight _ (addCoordinate _ _ _ u) ∈ _
  rw [dropHeight_addCoordinate]
  exact mem_image_of_mem _ (mem_univ _)

theorem stage_grid_ends {n : ℕ} (G : Finset (Space n)) (seed : ℝ) (k : ℕ) (x : Space n) (hx : x∈G) :
    appendHeight x 0 ∈ (heightStage G seed k).1 ∧
      appendHeight x (∑ j ∈ range k, coordinateWeight G seed j) ∈ (heightStage G seed k).1 := by
  induction k with
  | zero =>
    simpa [heightStage] using (show appendHeight x 0 ∈ G.image (fun y => appendHeight y 0) from mem_image_of_mem _ hx)
  | succ k ih =>
    refine ⟨mem_union_left _ ih.1,mem_union_right _ ?_⟩
    rw [sum_range_succ]
    change appendHeight x (_+coordinateWeight G seed k) ∈ shifted (heightStage G seed k).1 (coordinateWeight G seed k • axis n)
    rw [mem_shifted_iff,appendHeight_add_axis,add_sub_cancel_right]
    exact ih.2

theorem local_bit_bounds {n : ℕ} (G : Finset (Space n)) (seed : ℝ) (k x : ℕ) :
    0≤bitHeight (coordinateWeight G seed) k x ∧
    bitHeight (coordinateWeight G seed) k x≤∑ j ∈ range k, coordinateWeight G seed j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos := (coordinateWeight_far n G seed k).2
    have non := stage_nonnegative G seed k
    rw [bitHeight_succ,sum_range_succ]
    split <;> constructor <;> linarith [ih.1,ih.2]

end
end ConvexHoles
