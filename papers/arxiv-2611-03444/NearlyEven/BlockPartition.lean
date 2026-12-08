import NearlyEven.Instance

namespace NearlyEven
open Finset
open scoped Classical
noncomputable section

/-- The partition of the unused vertices at a recursion step, including a
separate index for each equal-sized block. -/
structure BlockPartition {V : Type*} [DecidableEq V] (B : Finset V) (s b m : ℕ) where
  A : Finset V
  block : Fin b→Finset V
  A_card : A.card=s
  block_card : ∀i,(block i).card=m
  A_disjoint : ∀i,Disjoint A (block i)
  disjoint : ∀i j,i≠j → Disjoint (block i) (block j)
  cover : A∪univ.biUnion block=B

variable {V : Type*} [DecidableEq V]

theorem blockPartition_exists {B : Finset V} {s b m : ℕ} (card : B.card=s+b*m) :
    Nonempty (BlockPartition B s b m) := by
  let Z := Fin s ⊕ (Fin b × Fin m)
  have size : Fintype.card Z=Fintype.card ↥B := by simp [Z,card]
  let e : Z≃↥B := Fintype.equivOfCardEq size
  let point (x : Z) : V := (e x).val
  have inj : Function.Injective point := fun _ _ h=>e.injective (Subtype.ext h)
  let A := univ.image (fun a : Fin s=>point (.inl a))
  let C (i : Fin b) := univ.image (fun j : Fin m=>point (.inr (i,j)))
  refine ⟨⟨A,C,?_,?_,?_,?_,?_⟩⟩
  · exact (card_image_of_injective _ (inj.comp Sum.inl_injective)).trans (by simp)
  · intro i
    apply (card_image_of_injective _ (fun x y h=>?_)).trans (by simp)
    exact (Prod.mk.inj (Sum.inr.inj (inj h))).2
  · intro i
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    cases inj h
  · intro i j diff
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,h⟩ := mem_image.mp hy
    exact diff (Prod.mk.inj (Sum.inr.inj (inj h))).1.symm
  · ext v
    constructor
    · intro h
      rcases mem_union.mp h with u|u
      · obtain ⟨a,_,rfl⟩ := mem_image.mp u
        exact (e (.inl a)).prop
      · obtain ⟨i,_,x⟩ := mem_biUnion.mp u
        obtain ⟨j,_,rfl⟩ := mem_image.mp x
        exact (e (.inr (i,j))).prop
    · intro h
      obtain ⟨z,eq⟩ := e.surjective ⟨v,h⟩
      cases z with
      | inl a => exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val eq⟩)
      | inr ij => exact mem_union_right _ (mem_biUnion.mpr ⟨ij.1,mem_univ _,mem_image.mpr
          ⟨ij.2,mem_univ _,congrArg Subtype.val eq⟩⟩)

namespace BlockPartition
variable {B : Finset V} {s b m : ℕ} (D : BlockPartition B s b m)

theorem A_subset : D.A⊆B := by
  exact (subset_union_left : D.A⊆D.A∪univ.biUnion D.block).trans D.cover.subset

theorem block_subset (i : Fin b) : D.block i⊆B :=
  ((subset_biUnion_of_mem D.block (mem_univ i)).trans subset_union_right).trans D.cover.subset

end BlockPartition
end
end NearlyEven
