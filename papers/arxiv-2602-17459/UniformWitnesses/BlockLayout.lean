import UniformWitnesses.Blocks
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace UniformWitnesses.Construction
open Finset
open scoped Classical
noncomputable section

/-- Place the special centers, their disjoint s-blocks, and the final center
on the stated finite ground set. -/
theorem exists_blocks {n a s : ℕ} (room : a+1+a*s≤n) :
    ∃ M : Blocks (Fin n) s, M.P.card=a := by
  let Tag := Unit ⊕ (Fin a ⊕ (Fin a × Fin s))
  obtain ⟨e : Tag ↪ Fin n⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Tag ≤ Fintype.card (Fin n) by simp [Tag]; omega)
  let z : Fin n := e (.inl ())
  let c (i : Fin a) : Fin n := e (.inr (.inl i))
  let b (i : Fin a) (j : Fin s) : Fin n := e (.inr (.inr (i,j)))
  have ci : Function.Injective c := fun _ _ eq => Sum.inl.inj (Sum.inr.inj (e.injective eq))
  have bi (i : Fin a) : Function.Injective (b i) := fun _ _ eq =>
    congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (e.injective eq)))
  let P := univ.image c
  let B (i : Fin a) := univ.image (b i)
  let S (x : Fin n) := if h : ∃ i, c i=x then B h.choose else ∅
  have atC (i : Fin a) : S (c i)=B i := by
    have ex : ∃ j, c j=c i := ⟨i,rfl⟩
    simp [S,ex,ci ex.choose_spec]
  have fresh : z∉P := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    have := e.injective eq
    contradiction
  have size (i : Fin n) (hi : i∈P) : (S i).card=s := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    rw [atC,show B v=univ.image (b v) from rfl,card_image_of_injective _ (bi v)]
    simp
  have out (i : Fin n) (hi : i∈P) : Disjoint (S i) (insert z P) := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    apply disjoint_left.mpr
    intro x hx hp
    rw [atC] at hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hp with eq|h
    · have := e.injective eq; contradiction
    · obtain ⟨i,_,eq⟩ := mem_image.mp h
      have bad := Sum.inr.inj (e.injective eq); contradiction
  have sep (i : Fin n) (hi : i∈P) (j : Fin n) (hj : j∈P) (ne : i≠j) : Disjoint (S i) (S j) := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    simp only [atC]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    obtain ⟨m,_,eq⟩ := mem_image.mp hy
    have same := Sum.inr.inj (Sum.inr.inj (e.injective eq))
    exact ne (congrArg c (congrArg Prod.fst same).symm)
  refine ⟨⟨z,P,fresh,S,size,out,sep⟩,?_⟩
  change (univ.image c).card=a
  rw [card_image_of_injective _ ci]
  simp

end
end UniformWitnesses.Construction
