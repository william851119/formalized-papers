import HypergraphJoints.ConeMaximum

namespace HypergraphJoints.Cone
open Finset Function
open scoped Classical
noncomputable section
variable {d : ℕ} {V : Type} [Fintype V] {H : Finset (Finset (Fin d))}

omit [Fintype V] in
theorem zero_contains {G : Finset (Finset V)} {D : Finset V} :
    Contains H 0 G D ↔ ∃ f : Fin d ↪ V, univ.map f=D ∧ ∀e∈H,e.map f∈G := by
  let z := (Equiv.sumEmpty (Fin d) (Fin 0)).toEmbedding
  have face (e : Finset (Fin d)) : (coneEdge 0 e).map z=e := by
    ext j
    constructor
    · rintro h
      obtain ⟨s,hs,rfl⟩:=mem_map.mp h
      cases s with
      | inl i => change i∈e; simpa [coneEdge] using hs
      | inr i => exact i.elim0
    · intro h
      exact mem_map.mpr ⟨Sum.inl j,by simpa [coneEdge] using h,rfl⟩
  have onlyLeft : (univ : Finset (Fin d)).map (Embedding.inl (β:=Fin 0))=univ := by
    ext s
    cases s with
    | inl j => simp
    | inr j => exact j.elim0
  constructor
  · rintro ⟨σ,eq,inc⟩
    refine ⟨Embedding.inl.trans σ,by rw [←map_map,onlyLeft,eq],?_⟩
    intro e he
    rw [←map_map]
    have left : coneEdge 0 e=e.map Embedding.inl := by simp [coneEdge]
    simpa only [left] using inc e he
  · rintro ⟨f,eq,inc⟩
    refine ⟨z.trans f,by rw [←map_map,map_univ_equiv]; exact eq,?_⟩
    intro e he
    rw [←map_map,face]
    exact inc e he

/-- Adding the same t vertices to every host edge embeds all original
supporting sets into supports of the coned pattern, with the same edge count. -/
theorem maximum_zero_le (noiso : NoIsolates H) (hd : 0<d) (t n : ℕ) :
    maximum H 0 n≤maximum H t n := by
  obtain ⟨V,inst,G,size,number⟩:=(maximum_spec noiso hd 0 n).1
  letI := inst
  let add (S : Finset V) := S.disjSum (univ : Finset (Fin t))
  have inject : Injective add := fun _ _ h=>(disjSum_inj.mp h).1
  let B := G.image add
  have budget : B.card=n := (card_image_of_injective _ inject).trans size
  have lifts {D : Finset V} (hD : D∈supports H 0 G) : add D∈supports H t B := by
    obtain ⟨f,eq,inc⟩:=zero_contains.mp (mem_supports.mp hD)
    let σ := f.sumMap (Embedding.refl (Fin t))
    have ex (e : Finset (Fin d)) : (coneEdge t e).map σ=add (e.map f) := by
      ext v
      cases v with
      | inl v =>
        simp only [coneEdge,add,inl_mem_disjSum,mem_map]
        constructor
        · rintro ⟨s,hs,eq⟩
          cases s with
          | inl i => exact ⟨i,inl_mem_disjSum.mp hs,Sum.inl.inj eq⟩
          | inr j => cases eq
        · rintro ⟨i,hi,rfl⟩; exact ⟨Sum.inl i,inl_mem_disjSum.mpr hi,rfl⟩
      | inr j => simp [add,mem_map,coneEdge,σ]
    refine mem_supports.mpr ⟨σ,?_,fun e he=>ex e ▸ mem_image_of_mem _ (inc e he)⟩
    have all : coneEdge t (univ : Finset (Fin d))=univ := by ext v; cases v <;> simp [coneEdge]
    rw [←all,ex,eq]
  calc
    maximum H 0 n = ((supports H 0 G).image add).card := by rw [card_image_of_injective _ inject,number]
    _ ≤ (supports H t B).card := card_le_card (by simpa [image_subset_iff] using fun D hD=>lifts (D:=D) hD)
    _ ≤ maximum H t n := (maximum_spec noiso hd t n).2 ⟨_,inferInstance,B,budget,rfl⟩

end
end HypergraphJoints.Cone
