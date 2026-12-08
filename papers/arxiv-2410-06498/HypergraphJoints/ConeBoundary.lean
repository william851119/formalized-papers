import HypergraphJoints.ConeMaximum

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section

/-- Definition 1.3 can lack a maximum for a pattern with an isolated
vertex. This includes a one-vertex cone over the edgeless zero-vertex
pattern. A host consisting of a single edge can have any number of vertices. -/
theorem isolated_singleton_unbounded {d t : ℕ} (size : d+t=1) :
    ¬BddAbove (attainable (∅ : Finset (Finset (Fin d))) t 1) := by
  rintro ⟨N,upper⟩
  let V := Fin (N+1)
  let G : Finset (Finset V) := {univ}
  let H : Finset (Finset (Fin d)) := ∅
  let S := supports H t G
  have card : Fintype.card (Fin d ⊕ Fin t)=1 := by simpa only [Fintype.card_sum,Fintype.card_fin] using size
  have subs : Subsingleton (Fin d ⊕ Fin t) := Fintype.card_le_one_iff_subsingleton.mp card.le
  have live : Nonempty (Fin d ⊕ Fin t) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := live
  have all (x : V) : {x}∈S := by
    let f : (Fin d ⊕ Fin t) ↪ V := ⟨fun _=>x,fun _ _ _=>subs.elim ..⟩
    apply mem_supports.mpr
    refine ⟨f,?_,by simp [H]⟩
    ext y
    simp only [mem_map,mem_univ,true_and,mem_singleton]
    exact ⟨fun ⟨_,eq⟩=>eq.symm,fun eq=>⟨a,eq.symm⟩⟩
  have low : N+1≤S.card := by
    have sub : (univ : Finset V).image singleton ⊆ S := image_subset_iff.mpr (fun x _=>all x)
    simpa only [card_image_of_injective _ singleton_injective,card_univ,Fintype.card_fin,V] using card_le_card sub
  have hi := upper (show S.card∈attainable H t 1 from ⟨V,inferInstance,G,card_singleton _,rfl⟩)
  omega

end
end HypergraphJoints.Cone
