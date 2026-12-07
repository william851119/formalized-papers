import SmallVC.MubayiZhaoWitness
import SmallVC.Partition

namespace SmallVC.MubayiZhao
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ}

omit [Fintype α] in
@[simp] theorem inter_transversal (I : Finset Bool) (Z : Finset α) :
    I.disjSum Z ∩ transversal α = I.disjSum ∅ := by
  rw [transversal,sum_inter,inter_univ,inter_empty]

omit [Fintype α] in
@[simp] theorem sdiff_transversal (I : Finset Bool) (Z : Finset α) :
    I.disjSum Z \ transversal α = (∅ : Finset Bool).disjSum Z := by
  ext x
  cases x <;> simp [transversal]

omit [Fintype α] in
@[simp] theorem disjoint_transversal (I : Finset Bool) (Z : Finset α) :
    Disjoint (I.disjSum Z) (transversal α) ↔ I=∅ := by
  rw [disjoint_iff_inter_eq_empty,inter_transversal,disjSum_eq_empty]
  simp

theorem double_partition (P : Data α d) (hd : 1≤d) {Z : Finset α} (sz : Z.card=d-1) :
    let A := (univ : Finset Bool).disjSum Z
    let F := family P
    let B := witness P
    let J := transversal α
    A∉partOne F B J d ∧ A∉partTwo F B J d ∧ A∉partThree F B J d ∧
      A∉partFour F B J d ∧ A∈partFive F B J d := by
  dsimp only
  simp only [partOne,partTwo,partThree,partFour,partFive,mem_filter,double_mem P sz,
    true_and,witness_double,inter_transversal,sdiff_transversal,disjoint_transversal,
    card_disjSum,card_univ,Fintype.card_bool,card_empty,add_zero,zero_add,sz,
    Finset.univ_nonempty.ne_empty,false_and,not_false_eq_true,subset_refl]
  simp [show d-1 ≠ d by omega]

/-- The single-tag rows are type 2 or 3 of the construction if their
outside d-set is exclusive, and type 4 if both sides contain it. -/
theorem single_partition (P : Data α d) (hd : 1≤d) (b : Bool) {Z : Finset α} (hZ : Z∈P.side b) :
    let A := ({b}:Finset Bool).disjSum Z
    let F := family P
    let B := witness P
    let J := transversal α
    A∉partOne F B J d ∧ (A∈partTwo F B J d ↔ Z∉P.side (!b)) ∧
      (A∈partThree F B J d ↔ Z∈P.side (!b)) ∧ A∉partFour F B J d ∧ A∉partFive F B J d := by
  have sz := side_size P b hZ
  dsimp only
  by_cases other : Z∈P.side (!b) <;>
    simp only [partOne,partTwo,partThree,partFour,partFive,mem_filter,single_mem P b hZ,
      true_and,witness_single,other,if_true,if_false,inter_transversal,sdiff_transversal,
      disjoint_transversal,card_disjSum,card_singleton,card_empty,add_zero,zero_add,sz,
      singleton_ne_empty,not_false_eq_true,false_and,not_true_eq_false,iff_true,iff_false,
      true_and,and_true,zero_ne_one] <;>
    first | rw [card_erase_of_mem (shared_marks P b hZ other).2,sz]; omega | omega

theorem partition (P : Data α d) (hd : 1≤d) :
    let F := family P
    let B := witness P
    let J := transversal α
    partOne F B J d = ∅ ∧
      partTwo F B J d ∪ partThree F B J d = slice {false} (P.side false) ∪ slice {true} (P.side true) ∧
      partFour F B J d = ∅ ∧ partFive F B J d = slice univ (Polynomial.layer α (d-1)) ∧
      partSix F B J d = ∅ := by
  dsimp only
  let U := slice {false} (P.side false) ∪ slice {true} (P.side true)
  let V := slice univ (Polynomial.layer α (d-1))
  let F := family P
  let B := witness P
  let J := transversal α
  have all (A : Finset (Bool ⊕ α)) (ha : A∈F) :
      A∉partOne F B J d ∧ (A∈partTwo F B J d ∪ partThree F B J d ↔ A∈U) ∧
      A∉partFour F B J d ∧ (A∈partFive F B J d ↔ A∈V) ∧ A∉partSix F B J d := by
    rcases family_cases ha with ⟨Z,sz,rfl⟩|⟨b,Z,hZ,rfl⟩
    · obtain ⟨a,b,c,e,f⟩ := double_partition P hd sz
      have ru : (univ : Finset Bool).disjSum Z ∉ U := by
        simp only [U,mem_union,mem_slice,toLeft_disjSum,toRight_disjSum,
          (singleton_ne_univ false).symm,(singleton_ne_univ true).symm,false_and,or_self,not_false_eq_true]
      have rv : (univ : Finset Bool).disjSum Z ∈ V := mem_slice.mpr (by simp [sz])
      refine ⟨a,iff_of_false (fun h => (mem_union.mp h).elim b c) ru,e,iff_of_true f rv,?_⟩
      exact fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_union_right _ f))
    · obtain ⟨a,h2,h3,e,f⟩ := single_partition P hd b hZ
      have some : ({b}:Finset Bool).disjSum Z ∈ partTwo F B J d ∪ partThree F B J d := by
        by_cases shared : Z∈P.side (!b)
        · exact mem_union_right _ (h3.mpr shared)
        · exact mem_union_left _ (h2.mpr shared)
      have ru : ({b}:Finset Bool).disjSum Z ∈ U := by
        cases b
        · exact mem_union_left _ (mem_slice.mpr (by simp [hZ]))
        · exact mem_union_right _ (mem_slice.mpr (by simp [hZ]))
      have rv : ({b}:Finset Bool).disjSum Z ∉ V := fun h =>
        singleton_ne_univ b (by simpa only [toLeft_disjSum] using (mem_slice.mp h).1)
      refine ⟨a,iff_of_true some ru,e,iff_of_false f rv,?_⟩
      exact fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_right _ some))
  have us : U ⊆ F := by
    intro A h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have vs : V ⊆ F := fun A h => mem_union_left _ (mem_union_left _ h)
  refine ⟨eq_empty_iff_forall_notMem.mpr (fun A h => (all A (mem_filter.mp h).1).1 h),?_,
    eq_empty_iff_forall_notMem.mpr (fun A h => (all A (mem_filter.mp h).1).2.2.1 h),?_,
    eq_empty_iff_forall_notMem.mpr (fun A h => (all A (mem_sdiff.mp h).1).2.2.2.2 h)⟩
  · ext A
    constructor
    · intro h
      have af : A∈F := (mem_union.mp h).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
      exact (all A af).2.1.mp h
    · exact fun h => (all A (us h)).2.1.mpr h
  · ext A
    exact ⟨fun h => (all A (mem_filter.mp h).1).2.2.2.1.mp h,fun h => (all A (vs h)).2.2.2.1.mpr h⟩

end
end SmallVC.MubayiZhao
