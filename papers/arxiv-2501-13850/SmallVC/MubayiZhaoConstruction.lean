import SmallVC.MubayiZhaoCounts

namespace SmallVC.MubayiZhao
open Finset
open scoped Classical
noncomputable section

/-- Sets containing neither marked element may be assigned to either
side. Both sides must contain every set containing both marks. -/
def assign {α : Type*} [DecidableEq α] [Fintype α] (d : ℕ) (m : Bool ↪ α)
    (choice : Finset α → Bool) : Data α d where
  mark := m
  distinct := m.injective
  side b := (Polynomial.layer α d).filter fun Z =>
    m b ∈ Z ∨ (m (!b) ∉ Z ∧ choice Z=b)
  cover := by
    ext Z
    simp only [mem_union,mem_filter,Bool.not_false,Bool.not_true]
    cases choice Z <;> simp <;> tauto
  shared Z := by
    simp only [mem_inter,mem_filter,Polynomial.mem_layer,Bool.not_false,Bool.not_true]
    cases choice Z <;> simp <;> tauto
  owns b Z sz h := mem_filter.mpr ⟨Polynomial.mem_layer.mpr sz,Or.inl h⟩

private theorem map_shatters {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {F : Finset (Finset α)} {S : Finset α} (sh : F.Shatters S) :
    (F.image (Finset.map e.toEmbedding)).Shatters (S.map e.toEmbedding) := by
  intro T sub
  obtain ⟨X,xf,eq⟩ := sh (map_symm_subset.mpr sub)
  refine ⟨X.map e.toEmbedding,mem_image_of_mem _ xf,?_⟩
  rw [←map_inter,eq]
  simp [map_map]

private theorem vc_mono_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (F : Finset (Finset α)) : F.vcDim ≤ (F.image (Finset.map e.toEmbedding)).vcDim := by
  apply Finset.sup_le
  intro S hs
  simpa only [card_map] using (map_shatters e (mem_shatterer.mp hs)).card_le_vcDim

/-- For every n≥2(d+1) the source construction gives the claimed size
and VC-dimension on the labeled ground set Fin n. -/
theorem exists_family {n d : ℕ} (hd : 2 ≤ d) (hn : 2*(d+1)≤n) :
    ∃ F : Finset (Finset (Fin n)), Uniform F (d+1) ∧ F.vcDim=d ∧
      F.card=(n-1).choose d+(n-4).choose (d-2) := by
  let α := Fin (n-2)
  let m : Bool ↪ α := ⟨fun b => ⟨if b then 1 else 0,by cases b <;> simp <;> omega⟩,by
    intro b c eq
    have h := congrArg Fin.val eq
    cases b <;> cases c <;> simp_all⟩
  let P := assign d m (fun _ => false)
  let H := family P
  have z : Fintype.card α = n-2 := Fintype.card_fin _
  let e : (Bool ⊕ α) ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_bool,z]; omega)
  let F := H.image (Finset.map e.toEmbedding)
  have un := uniform P (by omega)
  have s : H.vcDim=d := vcDim_eq P (by omega) (by rw [z]; omega)
  have fsize : F.card=H.card := card_image_of_injective _ (map_injective _)
  refine ⟨F,?_,?_,?_⟩
  · intro X hX
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
    rw [card_map,un A ha]
  · have h := vc_mono_map e.symm F
    have back : F.image (Finset.map e.symm.toEmbedding)=H := by
      ext X
      constructor
      · intro hx
        obtain ⟨Y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨A, ha, rfl⟩ := mem_image.mp hy
        simpa [map_map] using ha
      · intro hx
        refine mem_image.mpr ⟨X.map e.toEmbedding,mem_image_of_mem _ hx,?_⟩
        simp [map_map]
    rw [back] at h
    exact (h.antisymm (vc_mono_map e H)).trans s
  · rw [fsize,family_card P hd,z,show n-2+1=n-1 by omega,show n-2-2=n-4 by omega]

end
end SmallVC.MubayiZhao
