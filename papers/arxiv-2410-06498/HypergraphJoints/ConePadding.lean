import HypergraphJoints.ConeCopies

namespace HypergraphJoints.Cone
open Finset Function
open scoped Classical
noncomputable section
variable {d : ℕ} {V W : Type*} [Fintype V] [Fintype W]

/-- Renaming the host vertices preserves the distinct supporting sets. -/
theorem supports_embed (H : Finset (Finset (Fin d))) (t : ℕ) (G : Finset (Finset V))
    (B : Finset (Finset W)) (f : V↪W) (edges : ∀E∈G,E.map f∈B) :
    (supports H t G).card≤(supports H t B).card := by
  calc
    _ = ((supports H t G).image (map f)).card := (card_image_of_injective _ (map_injective f)).symm
    _ ≤ _ := by
      apply card_le_card
      intro D h
      obtain ⟨D,hD,rfl⟩:=mem_image.mp h
      obtain ⟨σ,eq,inc⟩:=mem_supports.mp hD
      refine mem_supports.mpr ⟨σ.trans f,by rw [←map_map,eq],?_⟩
      intro e he
      rw [←map_map]
      exact edges _ (inc e he)

/-- Pad an edge budget with singletons on fresh vertices. -/
theorem pad_host (H : Finset (Finset (Fin d))) (t n : ℕ) (G : Finset (Finset V))
    (budget : G.card≤n) : ∃B : Finset (Finset (V⊕Fin (n-G.card))),
    B.card=n ∧ (supports H t G).card≤(supports H t B).card := by
  let q := n-G.card
  let f : V ↪ V⊕Fin q := Embedding.inl
  let single : Fin q → Finset (V⊕Fin q) := fun j=>{Sum.inr j}
  let original := G.image (map f)
  let added := univ.image single
  have dis : Disjoint original added := by
    apply disjoint_left.mpr
    intro E ho ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp ha
    obtain ⟨D,_,eq⟩:=mem_image.mp ho
    have mem : (Sum.inr j : V⊕Fin q) ∈ D.map f := eq ▸ mem_singleton_self _
    obtain ⟨v,_,eq⟩:=mem_map.mp mem
    change Sum.inl v=Sum.inr j at eq
    contradiction
  refine ⟨original∪added,?_,supports_embed H t G _ f (fun E he => mem_union_left _ (mem_image_of_mem _ he))⟩
  rw [card_union_of_disjoint dis,card_image_of_injective _ (map_injective f),
    card_image_of_injective _ (show Injective single from fun x y eq=>Sum.inr.inj (singleton_injective eq)),
    card_univ,Fintype.card_fin]
  omega

end
end HypergraphJoints.Cone
