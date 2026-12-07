import SmallVC.PolynomialFaces

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Equality in (4) saturates both incidence estimates. Consequently
every d-face of an absent (d+1)-set occurs as the private trace of a member. -/
theorem topRows_saturated {F : Finset (Finset α)} {B : Finset α→Finset α} {d : ℕ}
    (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A))
    (large : d+1≤Fintype.card α)
    (tight : (topRows F B d).card=(Fintype.card α-1).choose d) :
    topRows F B d = F ∧
      ∀ Y∈layer α (d+1)\F, ∀ Z∈Y.powersetCard d, ∃ A∈F, B A=Z := by
  let n := Fintype.card α
  let D := topRows F B d
  let C := layer α (d+1)\F
  let rel (A Y : Finset α) := B A⊆Y
  have sub : F⊆layer α (d+1) := fun A h => mem_layer.mpr (uni A h)
  have total : F.card≤n.choose (d+1) := (card_le_card sub).trans_eq (layer_card _)
  have cardC : C.card=n.choose (d+1)-F.card := by dsimp only [C]; rw [card_sdiff_of_subset sub,layer_card]
  have rows : D.card≤F.card := card_le_card (filter_subset ..)
  have pos : 0<n := by change d+1≤n at large; omega
  have id : D.card*n=n.choose (d+1)*(d+1) := by
    change (topRows F B d).card*n=_
    rw [tight,Nat.mul_comm]
    simpa [Nat.sub_add_cancel pos] using Nat.add_one_mul_choose_eq (n-1) d
  have calcEq : D.card*(n-(d+1)) + D.card*(d+1) = C.card*(d+1)+F.card*(d+1) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel large,id,←Nat.add_mul,cardC,Nat.sub_add_cancel total]
  have cap : D.card*(n-(d+1)) ≤ C.card*(d+1) := by
    rw [cardC]; exact topRows_incidence uni miss
  have eqFC : F.card = D.card := by
    have product : F.card*(d+1) ≤ D.card*(d+1) := by omega
    exact (Nat.le_of_mul_le_mul_right product (by omega)).antisymm rows
  have eqDF : D=F := eq_of_subset_of_card_le (filter_subset ..) eqFC.le
  have exactInc : D.card*(n-(d+1))=C.card*(d+1) := by rw [eqFC] at calcEq; omega
  have low : D.card*(n-(d+1)) ≤ ∑ A∈D, (C.bipartiteAbove rel A).card := by
    calc _ = ∑ _A∈D, (n-(d+1)) := by simp
         _ ≤ _ := sum_le_sum fun A ha => fiber_bottom uni miss ha
  have bound (Y) (hy : Y∈C) : (D.bipartiteBelow rel Y).card ≤ d+1 :=
    fiber_top uni miss (mem_layer.mp (mem_sdiff.mp hy).1)
  have exactSum : (∑ Y∈C, (D.bipartiteBelow rel Y).card) = ∑ _Y∈C, (d+1) := by
    apply (sum_le_sum bound).antisymm
    rw [show (∑ _Y∈C, (d+1))=C.card*(d+1) by simp]
    rw [←exactInc,←sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    exact low
  have sat := (sum_eq_sum_iff_of_le bound).mp exactSum
  refine ⟨eqDF,?_⟩
  intro Y hy Z hz
  have incl : (D.bipartiteBelow rel Y).image B ⊆ Y.powersetCard d := fiber_top_image Y
  have inj : Set.InjOn B ((D.bipartiteBelow rel Y) : Set _) :=
    (witness_injective uni miss).mono fun _ h => (mem_filter.mp h).1
  have all : (D.bipartiteBelow rel Y).image B = Y.powersetCard d := by
    apply eq_of_subset_of_card_le incl
    rw [card_image_of_injOn inj,sat _ hy,card_powersetCard,mem_layer.mp (mem_sdiff.mp hy).1,
      Nat.choose_succ_self_right]
  obtain ⟨A,ha,eq⟩ := mem_image.mp (all.symm ▸ hz)
  exact ⟨A,eqDF ▸ (mem_filter.mp ha).1,eq⟩

end
end SmallVC.Polynomial
