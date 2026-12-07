import SmallVC.MubayiZhaoPartition
import Mathlib.Data.Fintype.Sum

namespace SmallVC.MubayiZhao
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ}

omit [Fintype α] in
private theorem slices_disjoint {I K : Finset Bool} (distinct : I≠K) (U V : Finset (Finset α)) :
    Disjoint (slice I U) (slice K V) := disjoint_left.mpr fun _ h g =>
  distinct ((mem_slice.mp h).1.symm.trans (mem_slice.mp g).1)

theorem side_inter_card (P : Data α d) (hd : 2≤d) :
    (P.side false ∩ P.side true).card = (Fintype.card α-2).choose (d-2) := by
  let M : Finset α := {P.mark false,P.mark true}
  have c : (M : Finset α).card=2 := card_pair (P.distinct.ne (by decide))
  have s : P.side false ∩ P.side true=(univ.powersetCard d).filter (M ⊆ ·) := by
    ext A
    rw [P.shared,mem_filter,mem_powersetCard_univ]
    change _ ↔ _ ∧ ({P.mark false,P.mark true}:Finset α) ⊆ A
    simp only [insert_subset_iff,singleton_subset_iff]
  rw [s,card_filter_powersetCard_subset _ _ _ (subset_univ M) (c ▸ hd),card_univ,c]

theorem single_rows_card (P : Data α d) (hd : 2≤d) :
    (slice {false} (P.side false) ∪ slice {true} (P.side true)).card =
      (Fintype.card α).choose d + (Fintype.card α-2).choose (d-2) := by
  rw [card_union_of_disjoint (slices_disjoint (by decide) _ _),card_slice,card_slice,
    ← card_union_add_card_inter,P.cover,Polynomial.layer_card,side_inter_card P hd]

theorem family_card (P : Data α d) (hd : 2≤d) :
    (family P).card = (Fintype.card α+1).choose d + (Fintype.card α-2).choose (d-2) := by
  rw [family,union_assoc,card_union_of_disjoint ((disjoint_union_right).mpr
    ⟨slices_disjoint (singleton_ne_univ false).symm _ _,slices_disjoint (singleton_ne_univ true).symm _ _⟩),
    card_slice,Polynomial.layer_card,single_rows_card P hd]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  rw [Nat.succ_sub_one,Nat.choose_succ_succ,Nat.add_assoc]

/-- Counts for the two near-injections, giving the sharpness comparison
of Claims 3.8 and 3.9 in this construction. The original ground set has
two more elements than α. -/
theorem partition_counts (P : Data α d) (hd : 2≤d) :
    let F := family P
    let w := witness P
    let J := transversal α
    (partOne F w J d).card=0 ∧
    (partTwo F w J d ∪ partThree F w J d).card=(Fintype.card α).choose d + (Fintype.card α-2).choose (d-2) ∧
    (partFour F w J d ∪ partFive F w J d).card=(Fintype.card α).choose (d-1) ∧
    (partSix F w J d).card=0 := by
  obtain ⟨one,two,four,five,six⟩ := partition P (by omega)
  simp only [one,two,four,five,six,empty_union,card_empty,single_rows_card P hd,card_slice,
    Polynomial.layer_card,and_self]

/-- The outside graph contains the entire d-uniform layer, so its missing
edge count and the associated value K may be taken to be zero. -/
theorem outside_complete (P : Data α d) :
    outsideEdges (family P) (transversal α) = (univ \ transversal α).powersetCard d := by
  ext S
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    obtain ⟨xf,one⟩ := mem_filter.mp hX
    rcases family_cases xf with ⟨Z,sz,rfl⟩|⟨b,Z,hZ,rfl⟩
    · simp only [inter_transversal,card_disjSum,card_empty,add_zero,card_univ,Fintype.card_bool] at one
      omega
    · apply mem_powersetCard.mpr
      exact ⟨sdiff_subset_sdiff (subset_univ _) (Subset.rfl),by rw [sdiff_transversal,card_disjSum,
        card_empty,zero_add,side_size P b hZ]⟩
  · intro h
    obtain ⟨out,sz⟩ := mem_powersetCard.mp h
    have left : S.toLeft=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact (mem_sdiff.mp (out (mem_toLeft.mp hb))).2 (inl_mem_disjSum.mpr (mem_univ b))
    have small : S.toRight.card=d := by
      have h := card_toLeft_add_card_toRight (u := S)
      simpa only [left,card_empty,zero_add,sz] using h
    have inG : S.toRight ∈ P.side false ∪ P.side true :=
      P.cover ▸ Polynomial.mem_layer.mpr small
    obtain ⟨b,hb⟩ : ∃ b : Bool, S.toRight∈P.side b := (mem_union.mp inG).elim
      (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    refine mem_image.mpr ⟨({b}:Finset Bool).disjSum S.toRight,mem_filter.mpr ⟨single_mem P b hb,?_⟩,?_⟩
    · rw [inter_transversal,card_disjSum,card_singleton,card_empty,add_zero]
    · rw [sdiff_transversal,disjSum_eq_iff]
      exact ⟨left.symm,rfl⟩

theorem vcDim_eq (P : Data α d) (hd : 1≤d) (hn : 2*d≤Fintype.card α) :
    (family P).vcDim = d := by
  have h1 := (vcDim_le_iff (uniform P hd)).mpr (fun S h => ⟨_,missing P S h⟩)
  apply h1.antisymm
  obtain ⟨Z,_,zsize⟩ := exists_subset_card_eq
    (s := (univ : Finset α)) (show d≤univ.card by rw [card_univ]; omega)
  let S := (∅ : Finset Bool).disjSum Z
  have sh : (family P).Shatters S := by
    intro A sub
    obtain ⟨al,ar⟩ := subset_disjSum.mp sub
    have left := subset_empty.mp al
    have arsize := card_le_card ar
    have avail : d-A.toRight.card ≤ ((univ : Finset α)\Z).card := by
      rw [card_sdiff_of_subset (subset_univ Z),card_univ,zsize]
      omega
    obtain ⟨T,ts,tSize⟩ := exists_subset_card_eq avail
    have dis : Disjoint Z T := disjoint_left.mpr fun _ hz ht => (mem_sdiff.mp (ts ht)).2 hz
    let W := A.toRight ∪ T
    have ws : W.card=d := by
      rw [show W=A.toRight ∪ T by rfl,card_union_of_disjoint (dis.mono_left ar),tSize]
      omega
    have wg : W∈P.side false ∪ P.side true := P.cover ▸ Polynomial.mem_layer.mpr ws
    obtain ⟨b,hb⟩ : ∃ b : Bool, W∈P.side b := (mem_union.mp wg).elim
      (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    refine ⟨({b}:Finset Bool).disjSum W,single_mem P b hb,?_⟩
    change (∅ : Finset Bool).disjSum Z ∩ ({b}:Finset Bool).disjSum W=A
    rw [sum_inter,empty_inter,disjSum_eq_iff]
    refine ⟨left.symm,?_⟩
    exact (inter_union_distrib_left Z A.toRight T).trans
      (by rw [inter_eq_right.mpr ar,disjoint_iff_inter_eq_empty.mp dis,union_empty])
  simpa only [S,card_disjSum,card_empty,zero_add,zsize] using sh.card_le_vcDim

end
end SmallVC.MubayiZhao
