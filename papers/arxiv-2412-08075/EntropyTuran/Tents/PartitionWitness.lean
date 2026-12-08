import EntropyTuran.Tents.TwoTent

namespace EntropyTuran.Tents
open CliquePowers Finset Function
open scoped Classical
noncomputable section
variable {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ} {G : Finset (Finset V)}

def allowed (z : U → V) (G : Finset (Finset V)) (E : Finset U) : Prop :=
  Set.InjOn z E ∧ ∃e∈G,E.image z ⊆ e

omit [DecidableEq U] in
theorem allowed_mono {z : U → V} {S T : Finset U} (sub : T ⊆ S) (h : allowed z G S) :
    allowed z G T := by
  obtain ⟨inj,e,mem,inc⟩ := h
  exact ⟨inj.mono sub,e,mem,(image_mono _ sub).trans inc⟩

/-- An allowed base and two allowed faces joining the apex to complementary
nonempty parts of the base give a forbidden tent. -/
theorem no_partition (free : TwoTentFree G k) (uni : Uniform G k) (z : U → V)
    (S A B : Finset U) (u : U) (out : u ∉ S) (size : S.card = k) (cover : A ∪ B = S)
    (sep : Disjoint A B) (ne : A.Nonempty) (nb : B.Nonempty)
    (base : allowed z G S) (ha : allowed z G (insert u A)) (hb : allowed z G (insert u B)) : False := by
  obtain ⟨inj,e,mem,sub⟩ := base
  have img : S.image z = e := eq_of_subset_of_card_le sub (by rw [uni _ mem,card_image_of_injOn inj,size])
  have onto : ∀ v : e, ∃ x ∈ S,z x = v := fun v => mem_image.mp (img.symm ▸ v.prop)
  let g : S ≃ e := Equiv.ofBijective (fun v => ⟨z v,sub (mem_image_of_mem _ v.prop)⟩)
    ⟨fun a b eq => Subtype.ext (inj a.prop b.prop (congrArg Subtype.val eq)), by
      intro v
      obtain ⟨x,hx,eq⟩ := onto v
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩
  let idx := (S.equivFinOfCardEq size).symm
  let s : Ordered G k := ⟨⟨e,mem⟩,idx.trans g⟩
  let D := univ.filter (fun j => (idx j).val ∈ A)
  have color (j : Fin k) : j ∈ D ↔ (idx j).val ∈ A := by simp [D]
  have other (j : Fin k) : j ∈ Dᶜ ↔ (idx j).val ∈ B := by
    rw [mem_compl,color]
    have hsub : S ⊆ A ∪ B := cover ▸ Subset.rfl
    have live := mem_union.mp (hsub (idx j).prop)
    exact ⟨fun h => live.resolve_left h,fun h a => disjoint_left.mp sep a h⟩
  have left : A ⊆ S := cover ▸ subset_union_left
  have right : B ⊆ S := cover ▸ subset_union_right
  have inD {C : Finset U} {I : Finset (Fin k)} (nn : C.Nonempty) (inside : C ⊆ S)
      (h : ∀j,j∈I ↔ (idx j).val ∈ C) : I.Nonempty := by
    obtain ⟨v,hv⟩ := nn
    let v' : S := ⟨v,inside hv⟩
    exact ⟨idx.symm v',(h _).mpr (by simpa [v'] using hv)⟩
  have fits {C : Finset U} {I : Finset (Fin k)} (inside : C ⊆ S)
      (h : ∀ j, j ∈ I ↔ (idx j).val ∈ C) (ok : allowed z G (insert u C)) : Fits G I s (z u) := by
    obtain ⟨injective,e',good,sub'⟩ := ok
    constructor
    · intro live
      obtain ⟨j,hj,eq⟩ := mem_image.mp live
      have hh := (h j).mp hj
      have id := injective (mem_insert_of_mem hh) (mem_insert_self _ _) eq
      exact out (id ▸ inside hh)
    · refine ⟨e',good, insert_subset (sub' (mem_image_of_mem _ (mem_insert_self _ _))) ?_⟩
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact sub' (mem_image_of_mem _ (mem_insert_of_mem ((h j).mp hj)))
  exact no_complementary_apex free uni (inD ne left color) (inD nb right other) s (z u)
    (fits left color ha) (fits right other hb)

end
end EntropyTuran.Tents
