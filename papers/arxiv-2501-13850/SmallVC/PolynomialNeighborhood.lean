import SmallVC.PolynomialFaces
import Mathlib.Data.Nat.Choose.Bounds

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Complete a fixed subset up to cardinality r by choosing its other vertices. -/
theorem containing_count {U : Finset (Finset α)} {r : ℕ} (u : Uniform U r) (Z : Finset α) :
    (U.filter (Z⊆·)).card ≤ (Fintype.card α).choose (r-Z.card) := by
  rw [←layer_card]
  apply card_le_card_of_injOn (fun X => X\Z)
  · intro X h
    obtain ⟨mem,sub⟩ := mem_filter.mp h
    apply mem_layer.mpr
    rw [card_sdiff_of_subset sub,u X mem]
  · intro X hx Y hy eq
    have e := congrArg (fun S : Finset α => Z∪S) eq
    simpa [union_sdiff_of_subset (mem_filter.mp hx).2,union_sdiff_of_subset (mem_filter.mp hy).2] using e

theorem biUnion_card_bound {ι β : Type*} [DecidableEq β] (S : Finset ι) (G : ι→Finset β) {k : ℕ}
    (bound : ∀ i∈S, (G i).card≤k) : (S.biUnion G).card≤S.card*k := by
  calc _ ≤ ∑ i∈S, (G i).card := card_biUnion_le
       _ ≤ ∑ _i∈S, k := sum_le_sum bound
       _ = _ := by simp

/-- The neighborhood of a (d+1)-set is covered by the cofaces of its d-faces. -/
theorem neighborhood_count {U : Finset (Finset α)} {d : ℕ} (u : Uniform U (d+1)) {A : Finset α}
    (size : A.card=d+1) : (U.filter (fun X => d≤(A∩X).card)).card≤(d+1)*Fintype.card α := by
  let faces := A.powersetCard d
  let G (Z : Finset α) := U.filter (Z⊆·)
  have sub : U.filter (fun X => d≤(A∩X).card) ⊆ faces.biUnion G := by
    intro X h
    obtain ⟨inU,sz⟩ := mem_filter.mp h
    obtain ⟨Z,inI,eq⟩ := exists_subset_card_eq sz
    exact mem_biUnion.mpr ⟨Z,mem_powersetCard.mpr ⟨inI.trans inter_subset_left,eq⟩,
      mem_filter.mpr ⟨inU,inI.trans inter_subset_right⟩⟩
  have bound (Z : Finset α) (hz : Z∈faces) : (G Z).card≤Fintype.card α := by
    simpa [(mem_powersetCard.mp hz).2] using containing_count u Z
  simpa [faces,size] using (card_le_card sub).trans (biUnion_card_bound faces G bound)

def heavyFaces (F : Finset (Finset α)) (B : Finset α→Finset α) (d γ : ℕ) :=
  (layer α d).filter (fun Z => γ≤(F.filter (fun A => Z⊆A ∧ (B A).card=d-2)).card)

/-- Double-counting the incidences defining D' gives its size estimate in (6). -/
theorem heavy_count {F : Finset (Finset α)} {B : Finset α→Finset α} {d γ : ℕ}
    (uni : Uniform F (d+1)) :
    (heavyFaces F B d γ).card*γ ≤ (F.filter (fun A => (B A).card=d-2)).card*(d+1) := by
  let rows := F.filter fun A => (B A).card=d-2
  apply card_mul_le_card_mul (fun (Z A : Finset α) => Z⊆A)
  · intro Z hz
    have eq : rows.bipartiteAbove (fun (W A : Finset α) => W⊆A) Z =
        F.filter (fun A => Z⊆A ∧ (B A).card=d-2) := by
      ext A; simp [rows,bipartiteAbove,and_left_comm,and_comm]
    rw [eq]
    exact (mem_filter.mp hz).2
  · intro A ha
    have sub : (heavyFaces F B d γ).bipartiteBelow (fun (W A : Finset α) => W⊆A) A ⊆ A.powersetCard d := by
      intro Z hz
      obtain ⟨h,sub⟩ := mem_filter.mp hz
      exact mem_powersetCard.mpr ⟨sub,mem_layer.mp (mem_filter.mp h).1⟩
    simpa [uni A (mem_filter.mp ha).1] using card_le_card sub

end
end SmallVC.Polynomial
