import HypergraphJoints.ConeFacets
import TightJoints.SetTheory.SixSets

namespace HypergraphJoints.Cone
open Finset Function KKEntropy.Questions TightJoints.SetTheory
open scoped Classical
noncomputable section
variable {d t : ℕ} {V : Type} [Fintype V]

/-- A partial-shadow certificate on a finite host can be transported to the
natural numbers used in the definition of the companion paper's minimum. -/
theorem certificate_bound {A G : Finset (Finset V)}
    (size : ∀D∈A,D.card=d+t) (uniform : ∀E∈G,E.card=d+t-1)
    (shadow : PartialShadow A G d) : partialMinimum (d+t) A.card t≤G.card := by
  let f : V↪ℕ := ⟨fun v=>(Fintype.equivFin V v).val,
    Fin.val_injective.comp (Fintype.equivFin V).injective⟩
  let B := A.image (map f)
  let U := G.image (map f)
  have cert : Certificate (d+t) A.card t B U := by
    constructor
    · exact card_image_of_injective _ (map_injective f)
    · intro S h
      obtain ⟨D,hD,rfl⟩:=mem_image.mp h
      rw [card_map,size D hD]
    · intro S h
      obtain ⟨E,hE,rfl⟩:=mem_image.mp h
      rw [card_map,uniform E hE]
    · intro S h
      obtain ⟨D,hD,rfl⟩:=mem_image.mp h
      rw [Nat.add_sub_cancel]
      apply (shadow D hD).trans
      exact card_le_card_of_injOn (map f) (fun E hE=>mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_filter.mp hE).1,map_subset_map.mpr (mem_filter.mp hE).2⟩)
        (map_injective f).injOn
  exact Nat.sInf_le (s:=achievable (d+t) A.card t) ⟨B,U,cert,card_image_of_injective _ (map_injective f)⟩

set_option maxHeartbeats 1200000 in
/-- The strict projection comparison on p. 2, using twelve edges and
the complete 3-uniform pattern on four vertices. -/
theorem strict_partial_shadow_example :
    maximum (facets 4) 0 12 < 6 ∧ 6≤maximum (facets 4) 1 12 := by
  have ni := facets_noIsolates (d:=4) (by decide)
  constructor
  · by_contra! six
    obtain ⟨V,inst,G,edges,points⟩:=(maximum_spec ni (by decide) 0 12).1
    letI := inst
    obtain ⟨A,sub,size⟩:=exists_subset_card_eq (points ▸ six : 6≤(supports (facets 4) 0 G).card)
    have cert := certificate_bound (d:=4) (t:=0) (A:=A) (G:=facetEdges 4 0 G)
      (fun D hD=>support_card (sub hD)) (fun E hE=>(mem_filter.mp hE).2)
      (fun D hD=>facets_partialShadow G D (sub hD))
    rw [size,Nat.add_zero,six_set_comparison.2] at cert
    have budget : (facetEdges 4 0 G).card≤12 := (card_filter_le ..).trans_eq edges
    omega
  · let A := (univ : Finset (Fin 6)).powersetCard 5
    let G := (univ : Finset (Fin 6)).powersetCard 4\
      ({{0,1,2,3},{0,1,4,5},{2,3,4,5}} : Finset (Finset (Fin 6)))
    have inc : PartialShadow A G 4 := by unfold PartialShadow; decide
    have sizes : ∀ D∈A,D.card=5 := fun _ h=>(mem_powersetCard.mp h).2
    have filter : facetEdges 4 1 G=G := by
      apply filter_true_of_mem
      intro E h
      exact (mem_powersetCard.mp (mem_sdiff.mp h).1).2
    have dec : (fun a b : Fin 6 => Classical.propDecidable (a=b))=instDecidableEqFin 6 :=
      Subsingleton.elim _ _
    have fit := supports_of_partialShadow (d:=4) (t:=1) (G:=G) (by decide) sizes (by
      rw [filter,dec]; exact inc)
    have edge : G.card=12 := by decide
    calc
      6 = A.card := by decide
      _ ≤ _ := card_le_card fit
      _ ≤ _ := (maximum_spec ni (by decide) 1 12).2 ⟨_,inferInstance,G,edge,rfl⟩

end
end HypergraphJoints.Cone
