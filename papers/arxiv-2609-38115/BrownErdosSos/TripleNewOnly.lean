import BrownErdosSos.TripleCounting

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (S : Seed V 3 2) {B : Graph (Next S)}

theorem new_only (sub : B⊆nextEdges S) (ne : B.Nonempty) (empty : old S B=∅) :
    B.card+2≤(vertices B).card ∧
    ((vertices B).card≤B.card+2 → ∃p : Pair S,B⊆diamond S p ∧ vertices B⊆block S p) := by
  have count := equation11 S B sub
  have vz : vertices (∅ : Graph V)=∅ := by simp [vertices]
  simp only [empty,vz,card_empty,Nat.add_zero,sdiff_empty] at count
  obtain ⟨x,hx⟩ := ne
  have act : (active S B).Nonempty := by
    rcases edge_cases S (sub hx) with ⟨e,he,rfl⟩|⟨p,v,hv,rfl⟩
    · have h : e∈old S B := mem_filter.mpr ⟨he,hx⟩
      simp [empty] at h
    · exact ⟨p,(active_iff S B).mpr ⟨v,mem_filter.mpr ⟨hv,hx⟩⟩⟩
  obtain ⟨p,hp⟩ := act
  obtain ⟨u,hu⟩ := (active_iff S B).mp hp
  have wpos := card_pos.mpr ⟨u,end_used S B hu⟩
  have ends_sub (q) : ends S B q⊆used S B := fun _ h=>end_used S B h
  have ones (small : (used S B).card≤1) : single S B=active S B := by
    apply Subset.antisymm (filter_subset ..)
    intro q hq
    have lower := card_pos.mpr ((active_iff S B).mp hq)
    have upper := (card_le_card (ends_sub q)).trans small
    exact mem_filter.mpr ⟨hq,by omega⟩
  have atLeast : 2≤(used S B).card+(single S B).card := by
    by_cases small : (used S B).card≤1
    · rw [ones small]
      have pos := card_pos.mpr ⟨p,hp⟩
      omega
    · omega
  refine ⟨by omega,?_⟩
  intro tight
  have only (q) (hq : q∈active S B) : q=p := by
    by_cases small : (used S B).card≤1
    · have wc := ones small
      have n : (active S B).card≤1 := by rw [←wc]; omega
      exact card_le_one.mp n q hq p hp
    · have no : single S B=∅ := card_eq_zero.mp (by omega)
      have full (s) (hs : s∈active S B) : s.val=used S B := by
        have eq := end_eq S B hs (by simp [no])
        apply eq_of_subset_of_card_le (eq ▸ ends_sub s)
        rw [pair_card]
        omega
      exact Subtype.ext ((full q hq).trans (full p hp).symm)
  have inc : B⊆diamond S p := by
    intro y hy
    rcases edge_cases S (sub hy) with ⟨e,he,rfl⟩|⟨q,v,hv,rfl⟩
    · have h : e∈old S B := mem_filter.mpr ⟨he,hy⟩
      simp [empty] at h
    · have mem := (active_iff S B).mpr ⟨v,mem_filter.mpr ⟨hv,hy⟩⟩
      rw [only q mem]
      exact mem_image_of_mem _ ((only q mem) ▸ hv)
  refine ⟨p,inc,?_⟩
  intro v hv
  obtain ⟨e,he,ve⟩ := mem_vertices.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (inc he)
  exact wing_sub S p hx ve

end
end BrownErdosSos.Triple
