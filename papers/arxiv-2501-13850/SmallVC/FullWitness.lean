import SmallVC.UniformWitness
import SmallVC.PolynomialStar

namespace SmallVC
open Finset Polynomial
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Theorem 5.1. With a missing d-face in each (d+1)-set, the optimal
families are precisely the full stars. -/
theorem theorem5_1 {F : Finset (Finset α)} {d : ℕ} (hdn : d+1 ≤ Fintype.card α)
    (uniform : Uniform F (d+1)) (witness : UniformWitness F d) :
    F.card ≤ (Fintype.card α-1).choose d ∧
    (F.card = (Fintype.card α-1).choose d ↔ ∃ v : α, F = fullStar v d) := by
  obtain ⟨B,spec⟩ := witness.select
  have miss (A) (ha : A∈F) := (spec A ha).1
  have all : topRows F B d = F := filter_eq_self.mpr fun A h => (spec A h).2
  simpa only [all] using And.intro (topRows_bound uniform miss hdn) (topRows_eq_iff_star uniform miss hdn)

/-- Partial-shadow incidence at the threshold needed in the second proof
of Theorem 5.1. Count d selected faces per member and at most n−d cofaces
per selected face. -/
private theorem partial_shadow_incidence {F G : Finset (Finset α)} {d : ℕ}
    (uniform : Uniform F (d+1)) (sizeG : Uniform G d)
    (faces : ∀ A ∈ F, d ≤ (G.filter (· ⊆ A)).card) :
    F.card*d ≤ G.card*(Fintype.card α-d) := by
  apply card_mul_le_card_mul (fun A W : Finset α => W ⊆ A) faces
  intro W wG
  have sub : F.bipartiteBelow (fun A W : Finset α => W ⊆ A) W ⊆
      (layer α (d+1)).filter (W ⊆ ·) := by
    intro A ha
    obtain ⟨af,wA⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_layer.mpr (uniform A af),wA⟩
  calc
    _ ≤ _ := card_le_card sub
    _ = _ := by
      rw [layer,card_filter_powersetCard_subset _ _ _ (subset_univ W) (by rw [sizeG W wG]; omega),
        sizeG W wG,card_univ]
      simp

/-- Theorem 5.1's alternate partial-shadow proof of the cardinality bound.
All faces except each member's private face form a family disjoint from
the private faces. The fixed-ground-size incidence estimate suffices. -/
theorem theorem5_1_partial {F : Finset (Finset α)} {d : ℕ}
    (hdn : d+1 ≤ Fintype.card α) (uniform : Uniform F (d+1)) (witness : UniformWitness F d) :
    F.card ≤ (Fintype.card α-1).choose d := by
  obtain ⟨B,spec⟩ := witness.select
  let n := Fintype.card α
  let all := layer α d
  let W := F.image B
  let G := (F.biUnion (fun A => A.powersetCard d)) \ W
  have inj : Set.InjOn B F := by
    intro A ha X hx eq
    exact (spec A ha).1.unique_superset uniform ha hx (spec A ha).2 (eq.symm ▸ (spec X hx).1.1)
  have pd : W.card=F.card := card_image_of_injOn inj
  have wsub : W ⊆ all := by
    intro S h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    exact mem_layer.mpr (spec A ha).2
  have gsize : Uniform G d := by
    intro S h
    obtain ⟨D,_,sub⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
    exact (mem_powersetCard.mp sub).2
  have roots (A) (ha : A∈F) : d ≤ (G.filter (· ⊆ A)).card := by
    have eligible : (B A) ∈ A.powersetCard d := mem_powersetCard.mpr ⟨(spec A ha).1.1,(spec A ha).2⟩
    have sub : (A.powersetCard d).erase (B A) ⊆ G.filter (· ⊆ A) := by
      intro S hS
      obtain ⟨ne,h⟩ := mem_erase.mp hS
      have sa := (mem_powersetCard.mp h).1
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A,ha,h⟩,?_⟩,sa⟩
      intro w
      obtain ⟨D,hd,eq⟩ := mem_image.mp w
      have ad := (spec D hd).1.unique_superset uniform hd ha (spec D hd).2 (eq.symm ▸ sa)
      exact ne (eq.symm.trans (congrArg B ad))
    simpa only [card_erase_of_mem eligible,card_powersetCard,uniform A ha,Nat.choose_succ_self_right,
      Nat.add_sub_cancel] using card_le_card sub
  have inc := partial_shadow_incidence uniform gsize roots
  have total : G.card+F.card ≤ n.choose d := by
    rw [←pd,←card_union_of_disjoint (show Disjoint G W from sdiff_disjoint)]
    exact (card_le_card (union_subset (fun A ha => mem_layer.mpr (gsize A ha)) wsub)).trans_eq (layer_card _)
  change d+1≤n at hdn
  have dn : d≤n := by omega
  have pn : 0<n := by omega
  have id : (n-1).choose d * n = n.choose d * (n-d) := by
    simpa only [Nat.sub_add_cancel pn] using Nat.choose_mul_succ_eq (n-1) d
  change F.card ≤ (n-1).choose d
  apply Nat.le_of_mul_le_mul_right _ pn
  rw [id]
  calc
    F.card * n = F.card*d + F.card*(n-d) := by rw [←Nat.mul_add,Nat.add_sub_of_le dn]
    _ ≤ (G.card+F.card)*(n-d) := by rw [Nat.add_mul]; exact Nat.add_le_add_right inc _
    _ ≤ _ := Nat.mul_le_mul_right _ total

end
end SmallVC
