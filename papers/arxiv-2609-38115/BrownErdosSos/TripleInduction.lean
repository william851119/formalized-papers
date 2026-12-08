import BrownErdosSos.TripleInitial
import BrownErdosSos.TripleNewOnly

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {S : Seed V 3 2} {B : Graph (Next S)}
variable {core : Finset V} {l : ℕ}

theorem old_sub : old S B⊆S.E := filter_subset ..

theorem mixed_tight (h : Properties S core l) (sub : B⊆nextEdges S) (tight : Tight B 1 2)
    (nonempty : (old S B).Nonempty) :
    Tight (old S B) 1 2 ∧ single S B=∅ ∧ used S B⊆vertices (old S B) := by
  have oldBound := h.sparse _ old_sub nonempty
  have count := equation11 S B sub
  have upper : (vertices B).card≤B.card+2 := by simpa using tight.2
  have zero : (used S B\vertices (old S B)).card=0 := by omega
  exact ⟨⟨nonempty,by simp; omega⟩,card_eq_zero.mp (by omega),Finset.sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)⟩

theorem old_delay (h : Properties S core l) (sub : B⊆nextEdges S) (tight : Tight B 1 2)
    (nonempty : (old S B).Nonempty) (activeNew : (active S B).Nonempty) :
    2*l+1≤(old S B).card := by
  obtain ⟨t,no,inside⟩ := mixed_tight h sub tight nonempty
  obtain ⟨p,hp⟩ := activeNew
  have eq := end_eq S B hp (by simp [no])
  apply h.delay (old S B) old_sub t p.val _ (pair_card S p) (pair_out S p)
  exact fun v hv=>inside (end_used S B (eq ▸ hv))

theorem grow_properties (h : Properties S core l) (pos : 1≤l) :
    Properties (grow S) (liftSet S core) (l+1) where
  count := by
    change 3*(nextEdges S).card=(nextPairs S).card+3
    rw [next_edge_card,next_pair_card]
    have val := h.count
    omega
  core_mem := lift_edge S h.core_mem
  sparse B sub nonempty := by
    rcases (old S B).eq_empty_or_nonempty with empty|oldB
    · exact (new_only S sub nonempty empty).1
    · have diff := equation11 S B sub
      have base := h.sparse _ old_sub oldB
      omega
  parity B sub tight three := by
    have lim : (vertices B).card≤B.card+2 := by simpa using tight.2
    rcases (old S B).eq_empty_or_nonempty with empty|oldB
    · obtain ⟨p,inc,_⟩ := (new_only S sub tight.1 empty).2 lim
      have small := (card_le_card inc).trans_eq (diamond_card S p)
      omega
    · obtain ⟨t,no,_⟩ := mixed_tight h sub tight oldB
      have count := count_edges S B sub
      simp only [no,card_empty,Nat.add_zero] at count
      have many : 2<(old S B).card := by
        rcases (active S B).eq_empty_or_nonempty with zero|activeNew
        · simp [zero] at count
          omega
        · have d := old_delay h sub tight oldB activeNew
          omega
      obtain ⟨contains,⟨q,hq⟩⟩ := h.parity _ old_sub t many
      exact ⟨(mem_filter.mp contains).2, q+(active S B).card,by omega⟩
  delay B sub tight z zb zc out := by
    have lim : (vertices B).card≤B.card+2 := by simpa using tight.2
    rcases (old S B).eq_empty_or_nonempty with empty|oldB
    · obtain ⟨p,_,inside⟩ := (new_only S sub tight.1 empty).2 lim
      exact (out (mem_union_right _ (mem_biUnion.mpr ⟨p,mem_univ _,
        mem_powersetCard.mpr ⟨zb.trans inside,zc⟩⟩))).elim
    · obtain ⟨_,no,_⟩ := mixed_tight h sub tight oldB
      have activeNew : (active S B).Nonempty := by
        by_contra! none
        have verts := vertices_decompose S B sub
        simp only [none,biUnion_empty,union_empty] at verts
        obtain ⟨eq,_⟩ := sub_lift S (zb.trans (subset_of_eq verts))
        have card := congrArg Finset.card eq
        rw [card_lift,zc] at card
        exact out (eq ▸ all_old_pairs S card.symm)
      have size := old_delay h sub tight oldB activeNew
      have count := count_edges S B sub
      have nz := card_pos.mpr activeNew
      simp only [no,card_empty,Nat.add_zero] at count
      omega

end
end BrownErdosSos.Triple
