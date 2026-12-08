import BrownErdosSos.TripleGrowth

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (S : Seed V 3 2)

theorem sub_lift {z : Finset (Next S)} {e : Finset V} (inc : z⊆liftSet S e) :
    z=liftSet S z.toLeft ∧ z.toLeft⊆e := by
  constructor
  · ext x
    rcases x with v|x
    · simp
    · simp only [inr_lift,iff_false]
      exact fun hx=>inr_lift S x e (inc hx)
  · exact fun v hv=>(inl_lift S v e).mp (inc (mem_toLeft.mp hv))

theorem lift_edge {e : Finset V} (he : e∈S.E) : liftSet S e∈nextEdges S :=
  mem_union_left _ (mem_image_of_mem _ he)
theorem wing_edge (p : Pair S) {v : V} (hv : v∈p.val) : wing S p v∈nextEdges S :=
  mem_union_right _ (mem_biUnion.mpr ⟨p,mem_univ _,mem_image_of_mem _ hv⟩)

theorem edge_cases {x : Finset (Next S)} (h : x∈nextEdges S) :
    (∃e∈S.E,liftSet S e=x) ∨ ∃p : Pair S,∃v∈p.val,wing S p v=x := by
  rcases mem_union.mp h with old|new
  · exact Or.inl (mem_image.mp old)
  · obtain ⟨p,_,hp⟩ := mem_biUnion.mp new
    exact Or.inr ⟨p,mem_image.mp hp⟩

def grow : Seed (Next S) 3 2 where
  E := nextEdges S
  J := nextPairs S
  nonemptyE := by
    obtain ⟨e,he⟩ := S.nonemptyE
    exact ⟨_,lift_edge S he⟩
  spanning := by
    apply eq_univ_of_forall
    rintro (v|⟨p,b⟩)
    · have hv : v∈vertices S.E := S.spanning ▸ mem_univ _
      obtain ⟨e,he,ve⟩ := mem_vertices.mp hv
      exact mem_vertices.mpr ⟨_,lift_edge S he,(inl_lift S v e).mpr ve⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (by rw [pair_card]; decide : 0<p.val.card)
      exact mem_vertices.mpr ⟨_,wing_edge S p hv,(inr_wing ..).mpr rfl⟩
  uniformE x hx := by
    rcases edge_cases S hx with ⟨e,he,rfl⟩|⟨p,v,_,rfl⟩
    · exact (card_lift ..).trans (S.uniformE e he)
    · exact card_wing ..
  uniformJ x hx := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (card_lift ..).trans (S.uniformJ _ he)
    · obtain ⟨_,_,hz⟩ := mem_biUnion.mp h
      exact (mem_powersetCard.mp hz).2
  reserved := by
    intro z hz
    simp only [shadow,mem_biUnion] at hz
    obtain ⟨x,hx,inc⟩ := hz
    obtain ⟨sub,zc⟩ := mem_powersetCard.mp inc
    rcases edge_cases S hx with ⟨e,he,rfl⟩|⟨p,v,hv,rfl⟩
    · obtain ⟨eq,_⟩ := sub_lift S sub
      have zcard := congrArg card eq
      rw [card_lift,zc] at zcard
      exact eq ▸ all_old_pairs S zcard.symm
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_univ _,mem_powersetCard.mpr
        ⟨sub.trans (wing_sub S p hv),zc⟩⟩)

end
end BrownErdosSos.Triple
