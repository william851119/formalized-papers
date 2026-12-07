import SmallVC.Partition
import SmallVC.Sunflower
import SmallVC.SmallLayers
import Mathlib.Tactic.Ring

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- In the sixth part the witness has at most d−2 elements outside J. -/
theorem partSix_outside {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J : Finset α} {d : ℕ} (hd : 2 ≤ d) (uniform : Uniform F (d+1))
    (wit : ∀ A ∈ F, Missing F A (w A)) {A : Finset α} (ha : A∈partSix F w J d) :
    (w A \ J).card ≤ d-2 := by
  obtain ⟨af,rest⟩ := mem_sdiff.mp ha
  have a := uniform A af
  have wlt := (wit A af).card_lt af
  have sub := (wit A af).1
  have inter : w A ∩ J ⊆ A ∩ J := inter_subset_inter_right sub
  have out : w A \ J ⊆ A \ J := Finset.sdiff_subset_sdiff sub (Subset.rfl)
  have ic := card_le_card inter
  have oc := card_le_card out
  have ac := card_sdiff_add_card_inter A J
  have wc := card_sdiff_add_card_inter (w A) J
  by_contra! large
  apply rest
  simp only [partOne,partTwo,partThree,partFour,partFive,mem_union,mem_filter,af,true_and]
  by_cases wi : (w A ∩ J).card = 0
  · have wd : Disjoint (w A) J := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp wi)
    by_cases maxed : (w A).card = d
    · exact Or.inl (Or.inr (Or.inl ⟨wd,maxed⟩))
    have sm : (w A).card = d-1 := by omega
    by_cases az : (A ∩ J).card = 0
    · exact Or.inl (Or.inl ⟨disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp az),wd,sm⟩)
    by_cases one : (A∩J).card=1
    · exact Or.inl (Or.inr (Or.inr ⟨one,wd,sm⟩))
    have same : w A \ J = A \ J := eq_of_subset_of_card_le out (by omega)
    exact Or.inr (Or.inr ⟨by omega,same ▸ sdiff_subset⟩)
  · have one : (w A ∩ J).card = 1 := by omega
    by_cases ai : (A∩J).card=1
    · exact Or.inr (Or.inl ⟨ai,one,by omega⟩)
    have same : w A \ J = A \ J := eq_of_subset_of_card_le out (by omega)
    exact Or.inr (Or.inr ⟨by omega,same ▸ sdiff_subset⟩)

/-- Claim 3.10. Choose up to two witness elements in J, leaving at most
d−2 arbitrary points. This count includes witnesses with zero or one
element in J as well as witnesses having more than two. -/
theorem partSix_card_of_fibers {n d M : ℕ} (hd : 2 ≤ d) {F : Finset (Finset (Fin n))}
    (w : Finset (Fin n) → Finset (Fin n)) (J : Finset (Fin n)) (nonempty : J.Nonempty)
    (uniform : Uniform F (d+1)) (wit : ∀ A ∈ F, Missing F A (w A))
    (fib : ∀ A, (F.filter (fun X => w X=A)).card ≤ M) :
    (partSix F w J d).card ≤ (3*(d-1)*M) * J.card^2 * n^(d-2) := by
  let T := partSix F w J d
  let choices := atMost J 2 ×ˢ atMost (univ : Finset (Fin n)) (d-2)
  let join (p : Finset (Fin n) × Finset (Fin n)) := p.1 ∪ p.2
  have sh (A : Finset (Fin n)) (ha : A∈T) : w A ∈ choices.image join := by
    have af := (mem_sdiff.mp ha).1
    have short := partSix_outside hd uniform wit ha
    have wlt := (wit A af).card_lt af
    have asize := uniform A af
    obtain ⟨P,sub,sz⟩ := exists_subset_card_eq (s:=w A ∩ J) (min_le_right 2 _)
    have wb : P ⊆ w A := sub.trans inter_subset_left
    have rest := card_sdiff_of_subset wb
    have whole := card_sdiff_add_card_inter (w A) J
    have sm : (w A \ P).card ≤ d-2 := by omega
    exact mem_image.mpr ⟨(P,w A \ P),mem_product.mpr ⟨mem_atMost (sub.trans inter_subset_right) (show P.card ≤ 2 by omega),
      mem_atMost (subset_univ _) sm⟩,union_sdiff_of_subset wb⟩
  have non := card_pos.mpr nonempty
  have un : 1 ≤ (univ : Finset (Fin n)).card := Nat.le_trans non (card_le_card (subset_univ J))
  have a := card_atMost non 2
  have b := card_atMost un (d-2)
  simp only [card_univ,Fintype.card_fin] at b
  calc
    T.card = ∑ A ∈ choices.image join, (T.filter (fun X => w X=A)).card :=
      card_eq_sum_card_fiberwise sh
    _ ≤ ∑ _A ∈ choices.image join, M := by
      apply sum_le_sum
      intro A _
      apply (card_le_card _).trans (fib A)
      intro X hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    _ = (choices.image join).card*M := by simp
    _ ≤ choices.card*M := Nat.mul_le_mul_right _ card_image_le
    _ ≤ ((2+1)*J.card^2)*((d-2+1)*n^(d-2))*M := by
      dsimp only [choices]
      rw [card_product]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
    _ = _ := by rw [show d-2+1=d-1 by omega]; ring


theorem claim3_10 {n d : ℕ} (hd : 2 ≤ d) {F : Finset (Finset (Fin n))}
    (w : Finset (Fin n) → Finset (Fin n)) (J : Finset (Fin n)) (nonempty : J.Nonempty)
    (uniform : Uniform F (d+1)) (largest : ∀ A ∈ F, LargestMissing F A (w A)) :
    (partSix F w J d).card ≤ (3*(d-1)*(((d+3)*(d+1)+1)^(d+1))) * J.card^2 * n^(d-2) :=
  partSix_card_of_fibers hd w J nonempty uniform (fun A hA => (largest A hA).1) (claim3_2 uniform largest)

end
end SmallVC
