import SmallVC.UpperTheorem

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

/-- Transfer the uniform upper estimate to the actual finite ground set
of a subfamily. The constants are unchanged under relabeling. -/
theorem theorem1_4_on (d : ℕ) (hd : 2≤d) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, ∀ {α : Type} [DecidableEq α] (V : Finset α), N≤V.card →
      ∀ F : Finset (Finset α), (∀ X∈F, X⊆V) → Uniform F (d+1) →
      (∀ X∈F, ∃ W, Missing F X W) →
      (F.card:ℝ) ≤ (V.card-1).choose d + A*(V.card:ℝ)^upperExponent d := by
  classical
  obtain ⟨a,ap,N,bound⟩ := theorem1_4 d hd
  refine ⟨a,ap,N,?_⟩
  intro α _ V size F support uniform missing
  let e := V.equivFin
  let incl := Function.Embedding.subtype (· ∈ V)
  let f (X : Finset α) := (X.subtype (·∈V)).map e.toEmbedding
  let inv := e.symm.toEmbedding.trans incl
  let G := F.image f
  have undo (X : Finset α) (sub : X⊆V) : (f X).map inv = X := by
    have cancel : e.toEmbedding.trans inv = incl := by ext x; simp [inv]
    rw [show f X=(X.subtype (·∈V)).map e.toEmbedding from rfl,map_map,cancel]
    exact subtype_map_of_mem (fun _ hx => sub hx)
  have sizeG : G.card = F.card := card_image_of_injOn fun X hx Y hy eq => by
    simpa only [undo X (support X hx),undo Y (support Y hy)] using congrArg (Finset.map inv) eq
  have uni : Uniform G (d+1) := by
    intro Y hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
    rw [← card_map (s:=f X) inv,undo X (support X hX),uniform X hX]
  have absent : ∀ X∈G, ∃ W, Missing G X W := by
    intro Y hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
    obtain ⟨W,hW⟩ := missing X hX
    refine ⟨f W,map_subset_map.mpr (subtype_mono hW.1),?_⟩
    intro Q hQ eq
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hQ
    apply hW.2 Z hZ
    simpa only [map_inter,undo X (support X hX),undo Z (support Z hZ),undo W (hW.1.trans (support X hX))]
      using congrArg (Finset.map inv) eq
  simpa only [sizeG,upperExponent] using bound V.card size G uni ((vcDim_le_iff uni).mpr absent)

end
end SmallVC
