import BrownErdosSos.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t k : ℕ}

/-- Greedy deletion partitions the edges removed from a hypergraph into
pairwise edge-disjoint blocks; the residual graph is clean. -/
theorem delete_blocks (H : Graph V) (d t k : ℕ) :
    ∃ (K : Graph V) (M : Finset (Graph V)),K⊆H ∧ Clean K d t k ∧
      (∀B∈M,B⊆H ∧ Block B d t k) ∧ (M : Set (Graph V)).PairwiseDisjoint id ∧
      H.card=K.card+∑B∈M,B.card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases ok : Clean H d t k
    · exact ⟨H,∅,Subset.rfl,ok,by simp,by simp,by simp⟩
    unfold Clean at ok
    push Not at ok
    obtain ⟨B,inH,block⟩ := ok
    have pos := block.1
    have prop : H\B ⊂ H := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      intro eq
      obtain ⟨e,mem⟩ := card_pos.mp pos
      exact (mem_sdiff.mp (eq ▸ inH mem)).2 mem
    obtain ⟨K,M,sub,clear,blocks,apart,cost⟩ := ih _ prop
    have dis (C) (hc : C∈M) : Disjoint B C := disjoint_left.mpr (fun _ h v=>(mem_sdiff.mp ((blocks _ hc).1 v)).2 h)
    have fresh : B∉M := fun h=>by
      obtain ⟨e,mem⟩ := card_pos.mp pos
      exact disjoint_left.mp (dis B h) mem mem
    refine ⟨K,insert B M,sub.trans sdiff_subset,clear,?_,?_,?_⟩
    · intro C hc
      rcases mem_insert.mp hc with rfl|hc
      · exact ⟨inH,block⟩
      · exact ⟨(blocks C hc).1.trans sdiff_subset,(blocks C hc).2⟩
    · intro x hx y hy ne
      change x∈insert B M at hx
      change y∈insert B M at hy
      rcases mem_insert.mp hx with hx|hx
      · subst x
        exact dis _ (mem_of_mem_insert_of_ne hy ne.symm)
      rcases mem_insert.mp hy with hy|hy
      · subst y; exact (dis _ hx).symm
      · exact apart hx hy ne
    · rw [sum_insert fresh]
      have count := card_sdiff_add_card_eq_card inH
      omega

theorem remSize_spec {k b : ℕ} (hk : 0<k) (hb : 0<b) :
    0<remSize k b ∧ remSize k b≤b ∧ ((k-1)/b)*b+remSize k b=k := by
  have rem := Nat.mod_lt (k-1) hb
  have div := Nat.mod_add_div (k-1) b
  rw [Nat.mul_comm b] at div
  unfold remSize
  omega

/-- Every deleted block admits a chosen root in its realizing final piece. -/
theorem block_root {r : ℕ} {B : Graph V} (un : Uniform B r) (tr : t≤r) (block : Block B d t k) :
    ∃ (R : Finset V) (S : Graph V), R.card=t-1 ∧ S⊆B ∧
      S.card=remSize k B.card ∧ (vertices S).card≤d*S.card+t ∧ R⊆vertices S := by
  obtain ⟨_,_,_,h⟩ := block
  obtain ⟨pos,S,inB,card,bound⟩ := h
  obtain ⟨e,he⟩ := card_pos.mp (card ▸ pos)
  have span := card_le_card (edge_subset_vertices he)
  rw [un e (inB he)] at span
  obtain ⟨R,sub,size⟩ := exists_subset_card_eq (s:=vertices S) (show t-1≤(vertices S).card by omega)
  exact ⟨R,S,size,inB,card,card ▸ bound,sub⟩

end
end BrownErdosSos
