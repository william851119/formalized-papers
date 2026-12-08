import VertexMinor.TargetPlacement

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- Extend a prescribed injection along a second injection, keeping its values on every root. -/
theorem fill_embedding {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X ↪ Y) (g : X ↪ Z) (room : Fintype.card Y≤Fintype.card Z) :
    ∃ all : Y ↪ Z, ∀x,all (f x)=g x := by
  let e := (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl {y // y∉Set.range f})).trans
    (Equiv.sumCompl (·∈Set.range f))
  obtain ⟨h,agree⟩ := extend_embedding (Y:={y // y∉Set.range f}) g (by
    have size := Fintype.card_congr e
    rw [Fintype.card_sum] at size
    omega)
  refine ⟨e.symm.toEmbedding.trans h,fun x=>?_⟩
  change h (e.symm (f x))=_
  rw [show f x=e (.inl x) from rfl,e.symm_apply_apply,agree]

abbrev PreL (v l m d : ℕ) := Fin m⊕(Fin v⊕(Fin l⊕Fin d))
abbrev PreR (u r m d : ℕ) := Fin u⊕(Fin m⊕(Fin r⊕Fin d))

def keepL (v l m d : ℕ) : Fin v⊕Fin l ↪ PreL v l m d :=
  ⟨Sum.elim (fun v=>.inr (.inl v)) (fun l=>.inr (.inr (.inl l))),
    by rintro (x|x) (y|y) h <;> simp_all⟩

def keepR (u r m d : ℕ) : Fin u⊕Fin r ↪ PreR u r m d :=
  ⟨Sum.elim Sum.inl (fun r=>.inr (.inr (.inl r))),by rintro (x|x) (y|y) h <;> simp_all⟩

theorem place {I J : Type*} [Fintype I] [Fintype J] {u v l r m d t : ℕ}
    (f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J)
    (roomL : m+v+l+d+2*t≤Fintype.card I) (roomR : u+m+r+d+2*t≤Fintype.card J) :
    ∃ (i : PreL v l m d⊕Fin (2*t) ↪ I) (j : PreR u r m d⊕Fin (2*t) ↪ J),
      (∀x,i (.inl (keepL v l m d x))=f x) ∧ (∀x,j (.inl (keepR u r m d x))=g x) := by
  let pushL := (keepL v l m d).trans (Function.Embedding.inl : PreL v l m d ↪ PreL v l m d⊕Fin (2*t))
  let pushR := (keepR u r m d).trans (Function.Embedding.inl : PreR u r m d ↪ PreR u r m d⊕Fin (2*t))
  have lc : Fintype.card (PreL v l m d⊕Fin (2*t))≤Fintype.card I := by
    simp only [PreL,Fintype.card_fin,Fintype.card_sum]; omega
  have rc : Fintype.card (PreR u r m d⊕Fin (2*t))≤Fintype.card J := by
    simp only [PreR,Fintype.card_fin,Fintype.card_sum]; omega
  obtain ⟨i,hi⟩ := fill_embedding pushL f lc
  obtain ⟨j,hj⟩ := fill_embedding pushR g rc
  exact ⟨i,j,hi,hj⟩

end
end VertexMinor.Bipartite
