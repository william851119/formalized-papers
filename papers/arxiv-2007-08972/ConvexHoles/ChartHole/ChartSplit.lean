import ConvexHoles.ChartHole.FullGrid

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

def chartSplitData {d m k : ℕ} (fit : k+1≤d) (large : 2≤m)
    (S : Finset (Space ((k+1)+1))) (sub : S ⊆ chartBox d m (k+1)) (p : Prefix) :
    SplitData (k+1) (treeCell S (chartWord d m (k+1)) (p.child false))
      (treeCell S (chartWord d m (k+1)) (p.child true)) := by
  let G := chartBox d m k
  let seed := (chartStage d m k).2
  let w := coordinateWeight G seed
  let j := m-(p.len+1)
  let c := prefixOffset w m p
  let H := ∑ i ∈ range j,w i
  have height {x : Space ((k+1)+1)} (b : Bool) (h : x ∈ treeCell S (chartWord d m (k+1)) (p.child b)) :
      x (Fin.last _) = bitHeight w j (chartWord d m (k+1) x).val+(if b then w j else 0)+c := by
    obtain ⟨mem,matchp⟩ := mem_treeCell.mp h
    rw [chartHeight_eq fit (sub mem)]
    exact bitHeight_child matchp
  refine {
    ranges := fun i => chartRange d m i.val
    three := fun i => chartRange_three _ _ _ large
    Q := (heightStage G seed j).1
    c := c
    H := H
    t := w j
    gap_pos := ?_
    ok := (farHeight_spec _ _ _ (coordinateWeight_far _ G seed j).1).1
    grid := ?_
    coord := ?_
    lower := ?_
    upper := ?_ }
  · have a := (coordinateWeight_far _ G seed j).2
    have b := stage_nonnegative G seed j
    dsimp only [w]
    linarith
  · intro x hx
    exact stage_grid_ends G seed j x ((chartBox_iff (by omega : k≤d) x).mpr hx)
  · intro x hx i
    have inS := (mem_union.mp hx).elim (fun h => (mem_treeCell.mp h).1) (fun h => (mem_treeCell.mp h).1)
    exact ((chartBox_iff fit x).mp (sub inS)) i.castSucc
  · intro x hx
    rw [height false hx]
    have z := local_bit_bounds G seed j (chartWord d m (k+1) x).val
    dsimp only [w,H] at *
    simp only [Bool.false_eq_true,ite_false,add_zero]
    constructor <;> linarith [z.1,z.2]
  · intro x hx
    rw [height true hx]
    have z := local_bit_bounds G seed j (chartWord d m (k+1) x).val
    dsimp only [w,H] at *
    simp only [ite_true]
    constructor <;> linarith [z.1,z.2]

theorem chartCell_disjoint {α : Type*} {m : ℕ} (S : Finset α) (w : α → BinaryWord m) (p : Prefix) :
    Disjoint (treeCell S w (p.child false)) (treeCell S w (p.child true)) := by
  apply Finset.disjoint_left.mpr
  intro x lo hi
  exact tree_child_disjoint p _ ⟨(mem_treeCell.mp lo).2,(mem_treeCell.mp hi).2⟩

theorem clean_from_fork {n m : ℕ} (S : Finset (Space (n+1))) (w : Space (n+1) → BinaryWord m)
    (z : BinaryWord m → ℝ) (mono : StrictMono z) (values : ∀ x∈S, x (Fin.last n)=z (w x))
    (p : Prefix) (short : p.len<m) {A : Finset (Space (n+1))}
    (ok : CleanHole ((treeCell S w (p.child false)) ∪ (treeCell S w (p.child true))) A) :
    CleanHole S A := by
  let C := treeCell S w (p.child false) ∪ treeCell S w (p.child true)
  have sub : C⊆S := Finset.union_subset (filter_subset ..) (filter_subset ..)
  have matchA {v} (hv : v∈A) : p.Matches (w v) := by
    rcases mem_union.mp (ok.1 hv) with h|h <;>
      simpa using Prefix.matches_parent (mem_treeCell.mp h).2
  refine ⟨ok.1.trans sub,ok.2.1,?_⟩
  intro u hu inside
  by_cases good : p.Matches (w u)
  · apply ok.2.2 u _ inside
    rcases Prefix.child_cases good short with lo|hi
    · exact mem_union_left _ (mem_treeCell.mpr ⟨hu,lo⟩)
    · exact mem_union_right _ (mem_treeCell.mpr ⟨hu,hi⟩)
  · let div (v : Space (n+1)) := (w v).val/2^(m-p.len)
    have ne : div u≠p.addr.val := fun h => good ⟨short.le,h⟩
    have ordered {v u' : Space (n+1)} (h : div v < div u') : w v<w u' := by
      by_contra! wrong
      exact h.not_ge (Nat.div_le_div_right wrong)
    let f : Space (n+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
    rcases lt_or_gt_of_ne ne with lo|hi
    · have sep : (A : Set _) ⊆ f ⁻¹' Ioi (f u) := by
        intro v hv
        change u (Fin.last n) < v (Fin.last n)
        rw [values u hu,values v (sub (ok.1 hv))]
        exact mono (ordered (lt_of_lt_of_eq lo (matchA hv).2.symm))
      exact (lt_irrefl (f u) (convexHull_min sep ((convex_Ioi _).linear_preimage f.toLinearMap) inside)).elim
    · have sep : (A : Set _) ⊆ f ⁻¹' Iio (f u) := by
        intro v hv
        change v (Fin.last n) < u (Fin.last n)
        rw [values u hu,values v (sub (ok.1 hv))]
        exact mono (ordered (lt_of_eq_of_lt (matchA hv).2 hi))
      exact (lt_irrefl (f u) (convexHull_min sep ((convex_Iio _).linear_preimage f.toLinearMap) inside)).elim

end
end ConvexHoles
