import BrownErdosSos.PackingConflicts
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I] {n : ℕ}

/-- Number of labelled tuples of copies whose entire image fits in a
specified finite set. Dropping injectivity gives the upper bound. -/
theorem tuples_in_support (T : Finset (Fin n)) :
    (univ.filter fun f : I→(V↪Fin n)=>∀ i,supportOf (f i)⊆T).card ≤
      T.card^(Fintype.card V*Fintype.card I) := by
  classical
  let F := univ.filter fun f : I→(V↪Fin n)=>∀ i,supportOf (f i)⊆T
  let code (f : F) (i : I) (v : V) : T :=
    ⟨f.val i v,(mem_filter.mp f.prop).2 i (mem_map.mpr ⟨v,mem_univ _,rfl⟩)⟩
  have inj : Function.Injective code := by
    intro f g eq
    apply Subtype.ext
    funext i
    apply Function.Embedding.ext
    intro v
    exact congrArg Subtype.val (congrFun (congrFun eq i) v)
  simpa only [Fintype.card_coe,Fintype.card_fun,←pow_mul] using Fintype.card_le_of_injective code inj

def smallSupport (root : Finset (Fin n)) (k : ℕ) : Finset (I→(V↪Fin n)) :=
  univ.filter fun f=>(univ.biUnion (fun i=>supportOf (f i)\root)).card≤k

theorem mem_smallSupport (root : Finset (Fin n)) (k : ℕ) (f : I→(V↪Fin n)) :
    f∈smallSupport root k ↔ (univ.biUnion (fun i=>supportOf (f i)\root)).card≤k := by
  simp [smallSupport]

/-- If a tuple uses at most k ambient vertices beyond a prescribed root,
choose those k labels first, then encode the images of each copy inside
their union with the root. -/
theorem small_support_count (root : Finset (Fin n)) {k : ℕ} (fits : k≤n) :
    (smallSupport (I:=I) (V:=V) root k).card ≤
      n^k*(root.card+k)^(Fintype.card V*Fintype.card I) := by
  classical
  unfold smallSupport
  let keys := (univ : Finset (Fin n)).powersetCard k
  let family (T : Finset (Fin n)) := univ.filter fun f : I→(V↪Fin n)=>∀i,supportOf (f i)⊆root∪T
  have cover : (univ.filter fun f : I→(V↪Fin n)=>
      (univ.biUnion (fun i=>supportOf (f i)\root)).card≤k) ⊆ keys.biUnion family := by
    intro f h
    obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) (mem_filter.mp h).2
      (by simpa using fits)
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,size⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i v hv
    by_cases inside : v∈root
    · exact mem_union_left _ inside
    · exact mem_union_right _ (sub (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hv,inside⟩⟩))
  have each (T : Finset (Fin n)) (hT : T∈keys) : (family T).card≤(root.card+k)^(Fintype.card V*Fintype.card I) :=
    (tuples_in_support (root∪T)).trans (Nat.pow_le_pow_left (by
      simpa only [(mem_powersetCard.mp hT).2] using card_union_le root T) _)
  have sum := sum_le_sum each
  have cap := (card_le_card cover).trans ((card_biUnion_le ..).trans sum)
  simp only [keys,card_powersetCard,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow n k))

end
end BrownErdosSos.Packing
