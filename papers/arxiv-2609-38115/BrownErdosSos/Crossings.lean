import BrownErdosSos.Tree

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H F : Graph V} {d t k : ℕ}

/-- One crossing set per attachment of the component tree, with its
associated supporting diamond. -/
structure Crossings (F : Graph V) (t : ℕ) where
  sets : Graph V
  support : Finset V → Graph V
  count : sets.card+1=F.card
  arity : ∀q∈sets,q.card=t
  outside : ∀q∈sets,q∉shadow F t
  inside : ∀q∈sets,support q⊆F
  size : ∀q∈sets,(support q).card=2
  connected : ∀q∈sets,TConnected t (support q)
  contains : ∀q∈sets,q⊆vertices (support q)
  exclusive : ∀q∈sets,∀s∈sets,q≠s → ¬q⊆vertices (support s)

theorem Crossings.injOn (C : Crossings F t) : Set.InjOn C.support C.sets := by
  intro q hq s hs eq
  by_contra ne
  exact C.exclusive q hq s hs ne (eq ▸ C.contains q hq)

theorem TConnected.crossings (conn : TConnected t F) (sub : F⊆H) (un : Uniform H (d+t))
    (ht : 2≤t) (hd : 0<d) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    Nonempty (Crossings F t) := by
  induction conn with
  | one e =>
    exact ⟨⟨∅,fun _=>∅,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
  | @attach B e p old parent fresh touch ih =>
    have subB : B⊆H := (subset_insert ..).trans sub
    obtain ⟨C⟩ := ih subB
    obtain ⟨size,meet⟩ := tree_attachment old parent fresh touch sub un hk free clean
    obtain ⟨q,cq,qsub,qNew,qOld⟩ := exists_crossing ht hd (un e (sub (mem_insert_self ..)))
      (un p (subB parent)) size meet
    have oldSpan {s} (hs : s∈C.sets) : s⊆vertices B := (C.contains s hs).trans (vertices_mono (C.inside s hs))
    have outsideParent {s} (hs : s∈C.sets) : ¬s⊆p := fun sp=>
      C.outside s hs (mem_shadow.mpr ⟨p,parent,sp,C.arity s hs⟩)
    have cannot {s} (hs : s∈C.sets) : ¬s⊆e∪p := by
      intro cover
      apply outsideParent hs
      intro x hx
      rcases mem_union.mp (cover hx) with xe|xp
      · exact (mem_inter.mp (meet ▸ mem_inter.mpr ⟨xe,oldSpan hs hx⟩)).2
      · exact xp
    have freshQ : q∉C.sets := fun h=>qNew (oldSpan h)
    have ep : e≠p := fun eq=>fresh (eq ▸ parent)
    let supp (s : Finset V) : Graph V := if s=q then {e,p} else C.support s
    have ord : TConnected t ({e,p} : Graph V) := (TConnected.one (t:=t) p).attach (mem_singleton_self _)
      (by simpa using ep) touch
    refine ⟨⟨insert q C.sets,supp,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [card_insert_of_notMem freshQ,card_insert_of_notMem fresh,C.count]
    · intro s hs; rcases mem_insert.mp hs with rfl|h
      · exact cq
      · exact C.arity _ h
    · intro s hs sh
      obtain ⟨a,mem,sa,_⟩ := mem_shadow.mp sh
      rcases mem_insert.mp hs with rfl|h
      · rcases mem_insert.mp mem with rfl|aB
        · exact qOld sa
        · exact qNew (sa.trans (edge_subset_vertices aB))
      · rcases mem_insert.mp mem with rfl|aB
        · exact cannot h (sa.trans subset_union_left)
        · exact C.outside _ h (mem_shadow.mpr ⟨a,aB,sa,C.arity _ h⟩)
    · intro s hs; rcases eq_or_ne s q with rfl|ne
      · simpa [supp] using (insert_subset (mem_insert_self ..)
          (singleton_subset_iff.mpr (mem_insert_of_mem parent)) : {e,p}⊆insert e B)
      · simpa [supp,ne] using (C.inside s (mem_of_mem_insert_of_ne hs ne)).trans (subset_insert e B)
    · intro s hs; rcases eq_or_ne s q with rfl|ne
      · simp [supp,ep]
      · simpa [supp,ne] using C.size s (mem_of_mem_insert_of_ne hs ne)
    · intro s hs; rcases eq_or_ne s q with rfl|ne
      · simpa [supp] using ord
      · simpa [supp,ne] using C.connected s (mem_of_mem_insert_of_ne hs ne)
    · intro s hs; rcases eq_or_ne s q with rfl|ne
      · simpa [supp] using qsub
      · simpa [supp,ne] using C.contains s (mem_of_mem_insert_of_ne hs ne)
    · intro x hx s hs ne xs
      rcases eq_or_ne s q with rfl|sq
      · exact cannot (mem_of_mem_insert_of_ne hx ne) (by simpa [supp] using xs)
      have sc := mem_of_mem_insert_of_ne hs sq
      have xs' : x⊆vertices (C.support s) := by simpa [supp,sq] using xs
      rcases eq_or_ne x q with rfl|xq
      · exact qNew (xs'.trans (vertices_mono (C.inside s sc)))
      · exact C.exclusive x (mem_of_mem_insert_of_ne hx xq) s sc ne xs'

end
end BrownErdosSos
