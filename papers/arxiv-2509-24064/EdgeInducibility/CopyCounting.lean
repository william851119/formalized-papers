import EdgeInducibility.Counts
import Mathlib.Data.Fintype.BigOperators

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

def imageSet (f : G ↪g H) := univ.map f.toEmbedding

private def isoOnImage (S : Finset W) (f : G ↪g H) (eq : imageSet G H f=S) : G ≃g H.induce (S:Set W) where
  toEquiv := Equiv.ofBijective (fun v => ⟨f v,eq ▸ mem_map.mpr ⟨v,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro v w h; exact f.injective (congrArg Subtype.val h)
    · rintro ⟨w,hw⟩
      obtain ⟨v,_,hv⟩ := mem_map.mp (eq.symm ▸ hw)
      exact ⟨v,Subtype.ext hv⟩)
  map_rel_iff' := f.map_rel_iff

private def fromIso (S : Finset W) (e : G ≃g H.induce (S:Set W)) : G ↪g H where
  toEmbedding := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  map_rel_iff' := e.map_rel_iff

omit [Fintype W] in
private theorem image_fromIso (S : Finset W) (e : G ≃g H.induce (S:Set W)) :
    imageSet G H (fromIso G H S e)=S := by
  ext w
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_map.mp h
    exact (e v).property
  · intro hw
    obtain ⟨v,hv⟩ := e.surjective (⟨w,hw⟩ : S)
    exact mem_map.mpr ⟨v,mem_univ _,congrArg Subtype.val hv⟩

def imageFiber (S : Finset W) : {f : G ↪g H // imageSet G H f=S} ≃ (G ≃g H.induce (S:Set W)) where
  toFun f := isoOnImage G H S f.val f.property
  invFun e := ⟨fromIso G H S e,image_fromIso G H S e⟩
  left_inv _ := Subtype.ext (RelEmbedding.ext (fun _ => rfl))
  right_inv _ := RelIso.ext (fun _ => Subtype.ext rfl)

private def translateIso (S : Finset W) (e : G ≃g H.induce (S:Set W)) :
    (G ≃g G) ≃ (G ≃g H.induce (S:Set W)) where
  toFun g := g.trans e
  invFun h := h.trans e.symm
  left_inv g := by ext v; exact e.symm_apply_apply _
  right_inv h := RelIso.ext (fun v => e.apply_symm_apply (h v))

/-- The induced embeddings with fixed image form one copy of the automorphism group. -/
theorem labelled_eq : labelled G H=copies G H*aut G := by
  classical
  have fiber (S : Finset W) : Fintype.card {f : G ↪g H // imageSet G H f=S} =
      if S∈copySets G H then aut G else 0 := by
    rw [Fintype.card_congr (imageFiber G H S)]
    by_cases mem : S∈copySets G H
    · obtain ⟨e⟩ := (mem_copySets G H S).mp mem
      exact (Fintype.card_congr (translateIso G H S e)).symm.trans (if_pos mem).symm
    · haveI : IsEmpty (G ≃g H.induce (S:Set W)) := not_nonempty_iff.mp (mt (mem_copySets G H S).mpr mem)
      simp [mem]
  have sum := Fintype.card_congr (Equiv.sigmaFiberEquiv (imageSet G H)).symm
  rw [Fintype.card_sigma] at sum
  simp only [fiber] at sum
  simpa [copies,copySets,labelled,←sum_filter] using sum

theorem card_copy {S : Finset W} (h : S∈copySets G H) : S.card=Fintype.card V := by
  obtain ⟨e⟩ := (mem_copySets ..).mp h
  simpa using (Fintype.card_congr e.toEquiv).symm

theorem copies_le_choose : copies G H≤(Fintype.card W).choose (Fintype.card V) := by
  have sub : copySets G H⊆(univ : Finset W).powersetCard (Fintype.card V) :=
    fun _ h => mem_powersetCard.mpr ⟨subset_univ _,card_copy G H h⟩
  simpa [copies] using card_le_card sub

end
end EdgeInducibility
