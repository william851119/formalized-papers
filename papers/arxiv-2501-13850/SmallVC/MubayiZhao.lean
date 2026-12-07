import SmallVC.PolynomialFaces
import Mathlib.Data.Finset.Sum

namespace SmallVC.MubayiZhao
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ}

/-- The two left coordinates are 1 and 2 in the paper. The marked elements
of the remaining ground type are 3 and 4. -/
structure Data (α : Type*) [DecidableEq α] [Fintype α] (d : ℕ) where
  mark : Bool → α
  distinct : Function.Injective mark
  side : Bool → Finset (Finset α)
  cover : side false ∪ side true = Polynomial.layer α d
  shared : ∀ Z, Z ∈ side false ∩ side true ↔
    Z.card=d ∧ mark false ∈ Z ∧ mark true ∈ Z
  owns : ∀ b Z, Z.card=d → mark b ∈ Z → Z ∈ side b

def slice (I : Finset Bool) (D : Finset (Finset α)) : Finset (Finset (Bool ⊕ α)) :=
  D.image I.disjSum

omit [Fintype α] in
@[simp] theorem mem_slice {I : Finset Bool} {D : Finset (Finset α)} {S : Finset (Bool ⊕ α)} :
    S ∈ slice I D ↔ S.toLeft=I ∧ S.toRight∈D := by
  constructor
  · rintro h
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp h
    simp [hZ]
  · rintro ⟨hL,hR⟩
    exact mem_image.mpr ⟨S.toRight,hR,(disjSum_eq_iff).mpr ⟨hL.symm,rfl⟩⟩

omit [Fintype α] in
@[simp] theorem card_slice (I : Finset Bool) (D : Finset (Finset α)) :
    (slice I D).card=D.card := card_image_of_injective _ fun _ _ e => (disjSum_inj.mp e).2

def family (P : Data α d) :=
  slice univ (Polynomial.layer α (d-1)) ∪ slice {false} (P.side false) ∪ slice {true} (P.side true)

def transversal (α : Type*) := (univ : Finset Bool).disjSum (∅ : Finset α)

def witness (P : Data α d) (S : Finset (Bool ⊕ α)) : Finset (Bool ⊕ α) :=
  let other := if false ∈ S.toLeft then true else false
  (∅ : Finset Bool).disjSum <|
    if S.toLeft=univ then S.toRight else
    if S.toRight∈P.side other then S.toRight.erase (P.mark other) else S.toRight

theorem singleton_ne_univ (b : Bool) : ({b} : Finset Bool) ≠ univ := by cases b <;> decide
theorem bool_ne_neg (b : Bool) : b≠(!b) := by cases b <;> decide

theorem mem_family_iff (P : Data α d) (S : Finset (Bool ⊕ α)) :
    S∈family P ↔ (S.toLeft=univ ∧ S.toRight.card=d-1) ∨
      ∃ b : Bool, S.toLeft={b} ∧ S.toRight∈P.side b := by
  simp only [family,mem_union,mem_slice,Polynomial.mem_layer,Bool.exists_bool]
  tauto

theorem family_cases {P : Data α d} {S : Finset (Bool ⊕ α)} (h : S ∈ family P) :
    (∃ Z : Finset α, Z.card=d-1 ∧ S=univ.disjSum Z) ∨
      ∃ (b : Bool) (Z : Finset α), Z∈P.side b ∧ S=({b}:Finset Bool).disjSum Z := by
  rcases (mem_family_iff P S).mp h with ⟨left,size⟩|⟨b,left,mem⟩
  · exact Or.inl ⟨_,size,(eq_disjSum_iff).mpr ⟨left,rfl⟩⟩
  · exact Or.inr ⟨b,_,mem,(eq_disjSum_iff).mpr ⟨left,rfl⟩⟩

theorem double_mem (P : Data α d) {Z : Finset α} (size : Z.card=d-1) :
    (univ : Finset Bool).disjSum Z ∈ family P := (mem_family_iff ..).mpr (Or.inl (by simp [size]))

theorem single_mem (P : Data α d) (b : Bool) {Z : Finset α} (hz : Z∈P.side b) :
    ({b}:Finset Bool).disjSum Z ∈ family P := (mem_family_iff ..).mpr (Or.inr ⟨b,by simp [hz]⟩)

theorem side_size (P : Data α d) (b : Bool) {Z : Finset α} (h : Z∈P.side b) : Z.card=d := by
  apply Polynomial.mem_layer.mp
  rw [← P.cover]
  cases b
  · exact mem_union_left _ h
  · exact mem_union_right _ h

theorem shared_marks (P : Data α d) (b : Bool) {Z : Finset α} (h : Z∈P.side b)
    (other : Z∈P.side (!b)) : P.mark b ∈ Z ∧ P.mark (!b) ∈ Z := by
  cases b
  · exact ((P.shared Z).mp (mem_inter.mpr ⟨h,other⟩)).2
  · exact ((P.shared Z).mp (mem_inter.mpr ⟨other,h⟩)).2.symm

@[simp] theorem witness_double (P : Data α d) (Z : Finset α) :
    witness P (univ.disjSum Z)=(∅:Finset Bool).disjSum Z := by simp [witness]

@[simp] theorem witness_single (P : Data α d) (b : Bool) (Z : Finset α) :
    witness P (({b}:Finset Bool).disjSum Z)=(∅:Finset Bool).disjSum
      (if Z∈P.side (!b) then Z.erase (P.mark (!b)) else Z) := by
  simp only [witness,toLeft_disjSum,toRight_disjSum,if_neg (singleton_ne_univ b)]
  cases b <;> simp

theorem uniform (P : Data α d) (hd : 1 ≤ d) : Uniform (family P) (d+1) := by
  intro S hS
  rcases family_cases hS with ⟨Z,sz,rfl⟩|⟨b,Z,hZ,rfl⟩
  · simp only [card_disjSum,card_univ,Fintype.card_bool,sz]
    omega
  · simp [side_size P b hZ,Nat.add_comm]

theorem missing (P : Data α d) (S : Finset (Bool ⊕ α)) (hs : S∈family P) :
    Missing (family P) S (witness P S) := by
  rcases family_cases hs with ⟨Z,sz,rfl⟩|⟨b,Z,hz,rfl⟩
  · rw [witness_double]
    refine ⟨disjSum_mono (empty_subset _) (Subset.rfl),?_⟩
    intro X hx eq
    have e := congrArg Finset.toLeft eq
    rcases family_cases hx with ⟨Y,_,rfl⟩|⟨b,Y,_,rfl⟩ <;> simp only [toLeft_inter,toLeft_disjSum,univ_inter] at e <;> simp at e
  · rw [witness_single]
    refine ⟨disjSum_mono (empty_subset _) (by split; exact erase_subset ..; rfl),?_⟩
    intro X hx eq
    have left := congrArg Finset.toLeft eq
    have right := congrArg Finset.toRight eq
    rcases family_cases hx with ⟨Y,_,rfl⟩|⟨j,Y,hy,rfl⟩
    · simp only [toLeft_inter,toLeft_disjSum,inter_univ] at left
      simp at left
    · have diff : b ≠ j := by
        rintro rfl
        simp only [toLeft_inter,toLeft_disjSum,inter_self] at left
        simp at left
      have jv : j=(!b) := by cases j <;> cases b <;> simp_all
      subst j
      simp only [toRight_inter,toRight_disjSum] at right
      by_cases overlap : Z∈P.side (!b)
      · rw [if_pos overlap] at right
        obtain ⟨own,other⟩ := shared_marks P b hz overlap
        have markne := P.distinct.ne (bool_ne_neg b)
        have w : P.mark b∈Y := (mem_inter.mp (right.symm ▸ mem_erase.mpr ⟨markne,own⟩)).2
        have both := shared_marks P b (P.owns b Y (side_size P (!b) hy) w) hy
        exact notMem_erase _ _ (right ▸ mem_inter.mpr ⟨other,both.2⟩)
      · rw [if_neg overlap] at right
        have same := eq_of_subset_of_card_le (inter_eq_left.mp right) (by rw [side_size P b hz,side_size P (!b) hy])
        exact overlap (same.symm ▸ hy)

end
end SmallVC.MubayiZhao
