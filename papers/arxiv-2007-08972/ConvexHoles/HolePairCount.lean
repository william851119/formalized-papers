import ConvexHoles.HoleCount
import Mathlib.Data.Nat.Choose.Basic

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Count fixed-size samples by a pair they contain in common with a
member of a four-element family. No incidence-graph drawing is needed. -/
theorem hole_pair_count {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α))
    (sz : ∀ A∈H,A.card=4 ∧ A⊆V) (big : 17≤V.card)
    (cover : ∀ W⊆V,W.card=17 → ∃ A∈H,∃ D⊆A,D⊆W ∧ D.card=2) :
    V.card.choose 2≤816*H.card := by
  let C (D : Finset α) := ((V\D).powersetCard 15).image (fun R => D∪R)
  let Q (A : Finset α) := (A.powersetCard 2).biUnion C
  have hit : V.powersetCard 17⊆H.biUnion Q := by
    intro W hw
    obtain ⟨vw,cw⟩ := mem_powersetCard.mp hw
    obtain ⟨A,ah,D,da,dw,dc⟩ := cover W vw cw
    apply mem_biUnion.mpr ⟨A,ah,?_⟩
    apply mem_biUnion.mpr ⟨D,mem_powersetCard.mpr ⟨da,dc⟩,?_⟩
    have sub : W\D⊆V\D := sdiff_subset_sdiff vw (fun _ h => h)
    refine mem_image.mpr ⟨W\D,mem_powersetCard.mpr ⟨sub,by rw [card_sdiff_of_subset dw,cw,dc]⟩,?_⟩
    ext x
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (h|h); exact dw h; exact h.1
    · intro h; by_cases hh : x∈D <;> tauto
  let c := (V.card-2).choose 15
  have bucket (A : Finset α) (ah : A∈H) : (Q A).card≤6*c := by
    have each (D : Finset α) (hd : D∈A.powersetCard 2) : (C D).card≤c := by
      obtain ⟨da,dc⟩ := mem_powersetCard.mp hd
      have dv := da.trans (sz A ah).2
      apply card_image_le.trans
      rw [card_powersetCard,card_sdiff_of_subset dv,dc]
    calc
      _ ≤ ∑ D∈A.powersetCard 2,(C D).card := card_biUnion_le
      _ ≤ ∑ _D∈A.powersetCard 2,c := sum_le_sum each
      _ = _ := by simp [card_powersetCard,(sz A ah).1,Nat.choose]
  have all : V.card.choose 17≤H.card*(6*c) := by
    rw [←card_powersetCard]
    calc
      _ ≤ (H.biUnion Q).card := card_le_card hit
      _ ≤ ∑ A∈H,(Q A).card := card_biUnion_le
      _ ≤ ∑ _A∈H,6*c := sum_le_sum bucket
      _ = _ := by simp
  have norm := Nat.choose_mul (n:=V.card) (s:=2) (k:=17) (by decide)
  change V.card.choose 17*136=V.card.choose 2*c at norm
  have mul := Nat.mul_le_mul_right 136 all
  rw [norm] at mul
  apply Nat.le_of_mul_le_mul_right _ (show 0<c from Nat.choose_pos (by omega))
  calc _ ≤ _ := mul
       _ = _ := by ring

end
end ConvexHoles
