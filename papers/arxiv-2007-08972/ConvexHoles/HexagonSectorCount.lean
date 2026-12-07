import ConvexHoles.HexagonSectorRuns
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- In the all-occupied case of Valtr §2.3, covering more than β outer
vertices forces exactly β+1. Each sector has an exclusive representative,
and a single outer vertex remains after choosing these representatives. -/
theorem occupied_sector_count {V : Type*} [DecidableEq V] {β : ℕ} [NeZero β]
    (A : Finset V) (S : Fin β → Finset V) (cover : univ.biUnion S=A)
    (polygon : 3≤β) (more : β<A.card)
    (runs : ∀i t,t<β → (sectorRun S i t).card≤t+1) :
    A.card=β+1 ∧ ∃a : Fin β ↪ V, (∀i,a i∈S i) ∧ (∀i j,i≠j → a i∉S j) ∧
      ∃z∈A,A \ (univ.image a)={z} := by
  let R (i : Fin β) := (univ.erase i).biUnion S
  let E (i : Fin β) := A \ R i
  have rbound (i : Fin β) : (R i).card≤β := remaining_sector_bound S i runs
  have own {i : Fin β} {x : V} (xe : x∈E i) : x∈S i := by
    obtain ⟨xa,xout⟩ := mem_sdiff.mp xe
    rw [←cover] at xa
    obtain ⟨j,_,xj⟩ := mem_biUnion.mp xa
    by_contra xi
    have ji : j≠i := fun eq => xi (eq ▸ xj)
    exact xout (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,xj⟩)
  have exclusive {i j : Fin β} {x : V} (xe : x∈E i) (ne : i≠j) : x∉S j :=
    fun xj => (mem_sdiff.mp xe).2 (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,xj⟩)
  have elower (i : Fin β) : A.card-β≤(E i).card :=
    (Nat.sub_le_sub_left (rbound i) A.card).trans (le_card_sdiff _ _)
  have leTwo : A.card≤β+2 := by
    let i : Fin β := 0
    have one := runs i 1 (by omega)
    have one' : (S i).card≤2 := by simpa [sectorRun] using one
    have leOne := card_le_card (s:=E i) (t:=S i) (fun _ h => own h)
    have lo := elower i
    omega
  have exactCard : A.card=β+1 := by
    by_contra wrong
    have eq : A.card=β+2 := by omega
    have atLeast (i : Fin β) : 2≤(E i).card := by
      have l := elower i
      omega
    have disj : ((univ : Finset (Fin β)) : Set (Fin β)).PairwiseDisjoint E := by
      intro i _ j _ ne
      exact Finset.disjoint_left.mpr (fun x xi xj => exclusive xi ne (own xj))
    have count := card_biUnion disj
    have coverE : univ.biUnion E ⊆ A := by
      intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp hi).1
    have sum := Finset.sum_le_sum (s:=univ) (fun i _ => atLeast i)
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    have upper := card_le_card coverE
    omega
  refine ⟨exactCard,?_⟩
  have nonempty (i : Fin β) : (E i).Nonempty := card_pos.mp (by
    have h := elower i
    omega)
  choose a ha using nonempty
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    exact exclusive (ha i) ne (eq ▸ own (ha j))
  let f : Fin β ↪ V := ⟨a,inj⟩
  have sub : univ.image f ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (ha i)).1
  have im : (univ.image f).card=β := by simp [card_image_of_injective _ f.injective]
  obtain ⟨z,rz⟩ := card_eq_one.mp (show (A \ univ.image f).card=1 by
    rw [card_sdiff_of_subset sub,exactCard,im]
    omega)
  exact ⟨f,fun i => own (ha i),fun i j ne => exclusive (ha i) ne,z,
    (mem_sdiff.mp (rz ▸ mem_singleton_self z)).1,rz⟩

end
end ConvexHoles.Hexagon
