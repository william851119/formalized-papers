import TightJoints.SetTheory.Realization

namespace TightJoints.SetTheory
open Finset Projected
open scoped Classical
noncomputable section
variable {V V' K : Type*} [Field K] [DecidableEq V] [DecidableEq V'] {r : ℕ} {k m : Fin r→ℕ}
    {δ : ℕ} {A : Finset (Finset V)} {F : Fin r→Finset (Finset V)}

private def relabel {A' : Finset (Finset V')} {F' : Fin r→Finset (Finset V')}
    (C : FlatModel K k m A' F') (p : ↥A ≃ ↥A') (f : ∀i, ↥(F i) ≃ ↥(F' i)) : FlatModel K k m A F where
  point := C.point ∘ p
  distinct := C.distinct.comp p.injective
  flat := fun i E => C.flat i (f i E)
  flat_nonempty := fun i E => C.flat_nonempty i (f i E)
  flat_dim := fun i E => C.flat_dim i (f i E)
  flat_injective := fun i lt => (C.flat_injective i lt).comp (f i).injective
  pick := fun P a => (f a.1).symm (C.pick (p P) a)
  pick_injective := fun P a b eq => C.pick_injective (p P) (by
    simpa only [Equiv.apply_symm_apply] using congrArg
      (fun z : Σ i, ↥(F i) => (⟨z.1,f z.1 z.2⟩ : Σ i, ↥(F' i))) eq)
  incident := fun P a => by simpa using C.incident (p P) a
  basis := fun P => C.basis (p P)
  basis_mem := fun P a j => by simpa using C.basis_mem (p P) a j

def ground (A : Finset (Finset V)) (F : Fin r→Finset (Finset V)) : Finset V :=
  A.biUnion id ∪ univ.biUnion (fun i => (F i).biUnion id)

/-- The ground set in the paper is the natural numbers. Only its finite
support enters the bound on the field size. -/
theorem realize_system (large : Fin (fieldSize (ground A F).card (dimension k m)) ↪ K)
    (hd : 0<dimension k m) (hk : ∀i,0<k i) (hm : ∀i,0<m i) (sys : JointSystem k m δ A F) :
    Nonempty (FlatModel K k m A F) := by
  classical
  let U := ground A F
  let cut (S : Finset V) := S.subtype (·∈U)
  let inc := Function.Embedding.subtype (fun v => v∈U)
  have sa {D : Finset V} (h : D∈A) : D⊆U := fun x hx =>
    mem_union_left _ (mem_biUnion.mpr ⟨D,h,hx⟩)
  have sf {i : Fin r} {E : Finset V} (h : E∈F i) : E⊆U := fun x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨E,h,hx⟩⟩)
  have recov {S : Finset V} (sub : S⊆U) : (cut S).map inc=S := subtype_map_of_mem (p:=(·∈U)) sub
  have size {S : Finset V} (sub : S⊆U) : (cut S).card=S.card :=
    (card_map inc).symm.trans (congrArg card (recov sub))
  let Ac := A.image cut
  let Fc (i : Fin r) := (F i).image cut
  have sys' : JointSystem k m δ Ac Fc := by
    constructor
    · rintro i E he
      obtain ⟨B,hB,rfl⟩ := mem_image.mp he
      exact (size (sf hB)).trans (sys.1 i B hB)
    · rintro P hp
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hp
      obtain ⟨dc,B,ch,dis⟩ := sys.2 D hD
      have diff (a : Slot m) : (cut D\cut (B a)).map inc=D\B a := by
        rw [map_sdiff,recov (sa hD),recov (sf (ch a).1)]
      refine ⟨(size (sa hD)).trans dc,fun a => cut (B a),?_,?_⟩
      · intro a
        exact ⟨mem_image_of_mem _ (ch a).1,subtype_mono (ch a).2.1,
          (card_map inc).symm.trans ((congrArg card (diff a)).trans (ch a).2.2)⟩
      · intro a b ne
        apply (disjoint_map inc).mp
        simpa only [diff] using dis ne
  have eqv (S : Finset (Finset V)) (sub : ∀x∈S,x⊆U) : ↥S ≃ ↥(S.image cut) :=
    Equiv.ofBijective (fun z => ⟨cut z.val,mem_image_of_mem _ z.property⟩)
      ⟨fun x y eq => Subtype.ext ((recov (sub _ x.property)).symm.trans
        ((congrArg (fun z : ↥(S.image cut) => z.val.map inc) eq).trans (recov (sub _ y.property)))),
        fun z => by obtain ⟨x,hx,eq⟩ := mem_image.mp z.property; exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩
  obtain ⟨C⟩ := realize_large (V:=↥U) (K:=K) (by simpa [U] using large) hd hk hm sys'
  exact ⟨relabel C (eqv A (fun _ h => sa h)) (fun i => eqv (F i) (fun _ h => sf h))⟩

theorem realize_infinite [Infinite K] (hd : 0<dimension k m) (hk : ∀i,0<k i) (hm : ∀i,0<m i)
    (sys : JointSystem k m δ A F) : Nonempty (FlatModel K k m A F) :=
  realize_system (Fin.valEmbedding.trans (Infinite.natEmbedding K)) hd hk hm sys

end
end TightJoints.SetTheory
