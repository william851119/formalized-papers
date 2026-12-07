import ConvexHoles.HortonChart

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem bitHeight_eq_sum (w : ℕ → ℝ) (m n : ℕ) :
    bitHeight w m n=∑ j∈range m,if n.testBit j then w j else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [bitHeight_succ,ih,sum_range_succ]

def pointWeight (d m i : ℕ) : ℕ → ℝ :=
  match i with
  | 0 => firstWeight
  | k+1 =>
    let a := chartStage d m k
    coordinateWeight (univ.image a.1) a.2

private theorem stage_height {d m : ℕ} (x : BinaryPoint (d+1) m) (k : ℕ) (fit : k≤d)
    (j : Fin (k+1)) :
    (chartStage d m k).1 x j=bitHeight (pointWeight d m j.val) m
      (x (Fin.castLE (Nat.succ_le_succ fit) j)).val := by
  induction k with
  | zero =>
    have jz : j=0 := Fin.ext (by have h := j.isLt; change j.val=0; omega)
    subst j
    exact realFirst_apply ..
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change appendHeight _ _ (Fin.last (k+1))=_
      rw [appendHeight_last]
      have eq : stageIndex d (k+1)=Fin.castLE (Nat.succ_le_succ fit) (Fin.last (k+1)) :=
        Fin.ext (min_eq_left fit)
      rw [eq]
      rfl
    · change appendHeight _ _ i.castSucc=_
      rw [appendHeight_castSucc]
      exact ih (by omega) i

theorem hortonPoint_coordinate {d m : ℕ} (x : BinaryPoint (d+1) m) (i : Fin (d+1)) :
    hortonPoint d m x i=∑ j∈range m,if (x i).val.testBit j then pointWeight d m i.val j else 0 := by
  rw [←bitHeight_eq_sum]
  exact stage_height x d le_rfl i

theorem coordinateWeight_far (d : ℕ) (G : Finset (Space d)) (seed : ℝ) (k : ℕ) :
    farHeight (heightStage G seed k).1 (heightStage G seed k).1 (axis d)≤coordinateWeight G seed k ∧
    2*(heightStage G seed k).2<coordinateWeight G seed k := by
  refine ⟨le_max_left ..,?_⟩
  have h : 2*(heightStage G seed k).2+1≤coordinateWeight G seed k := le_max_right ..
  linarith

theorem coordinateWeight_double (d : ℕ) (G : Finset (Space d)) (seed : ℝ) (k : ℕ) :
    2*coordinateWeight G seed k<coordinateWeight G seed (k+1) := by
  have h := (coordinateWeight_far d G seed (k+1)).2
  change 2*((heightStage G seed k).2+coordinateWeight G seed k)<_ at h
  linarith [stage_nonnegative G seed k]

end
end ConvexHoles
