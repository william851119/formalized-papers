import TightJoints.PackingConstruction
import TightJoints.SetTheory.CoordinateJoints

namespace TightJoints.Extremizer
open SetTheory Projected Curves Varieties Module Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ} {V K : Type*} [Fintype V] [Field K]
variable {t : V ↪ K} (N : Nodes t (dimension k m)) (hd : 0<dimension k m)
    (hk : ∀ i,k i≤dimension k m)

def point (T : Finset V) : Point (dimension k m) K := fun j => (vertex t T).eval (N.node j)

omit [Fintype V] in
include hd in
theorem point_injective : Function.Injective (point N) := by
  intro S T eq
  exact N.separates ⟨0,hd⟩ (congrFun eq ⟨0,hd⟩)

/-- Each label specifies a degree-one variety cut out by the complementary
hyperplanes. Its slot and its copy number provide the multiplicity. -/
def variety (l : Label (V:=V) k m) : Variety K (dimension k m) := by
  let S := vertexFlat (r:=dimension k m) N l.2.1.val
  have face := (mem_powersetCard.mp l.2.1.property).2
  have size : dimension k m-l.2.1.val.card=k l.1.1 := by rw [face]; have := hk l.1.1; omega
  exact Coordinate.flatVariety S ⟨_,AffineSubspace.self_mem_mk' ..⟩
    ((flat_dimension N _ hd (by rw [size]; exact hk _)).trans size)

@[simp] theorem variety_degree (l : Label (V:=V) k m) : (variety N hd hk l).degree=1 := rfl
@[simp] theorem variety_dim (l : Label (V:=V) k m) : (variety N hd hk l).dim=k l.1.1 := rfl

private theorem face_mem {T : Finset V} (σ : Position k m ≃ ↥T) (a : Slot m) (v : ↥T) :
    v.val∈(labelAt k m T σ a).2.1.val ↔ v∉(positions k m a).map σ.toEmbedding := by
  change v.val∈((imageCopy (positions k m a) σ).1ᶜ.map (Function.Embedding.subtype (·∈T))) ↔ _
  simp only [imageCopy_fst,mem_map,mem_compl,Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨w,hw,eq⟩
    exact (Subtype.ext eq : w=v) ▸ hw
  · exact fun h => ⟨v,h,rfl⟩

private theorem face_subset {T : Finset V} (σ : Position k m ≃ ↥T) (a : Slot m) :
    (labelAt k m T σ a).2.1.val⊆T := by
  intro v hv
  obtain ⟨w,_,rfl⟩ := mem_map.mp hv
  exact w.property

def slotEquiv {T : Finset V} (σ : Position k m ≃ ↥T) : Slot m ≃ edge k m T σ :=
  Equiv.ofBijective (fun a => ⟨labelAt k m T σ a,mem_image_of_mem _ (mem_univ a)⟩)
    ⟨fun _ _ eq => congrArg (fun l : edge k m T σ => l.val.1) eq,fun l => by
      obtain ⟨a,_,eq⟩ := mem_image.mp l.property
      exact ⟨a,Subtype.ext eq⟩⟩

def edgeIndices {T : Finset V} (σ : Position k m ≃ ↥T) :
    Position k m ≃ ((l : edge k m T σ) × Fin (variety N hd hk l.val).dim) :=
  Equiv.sigmaCongr (slotEquiv σ) fun _ => Equiv.refl _

/-- Every permutation supplies an actual joint of the varieties. The tangent
basis at a d-fold intersection comes from deleting one hyperplane at a time. -/
theorem edge_joint {T : Finset V} (σ : Position k m ≃ ↥T) :
    IsJoint (variety N hd hk) (point N T) (edge k m T σ) := by
  classical
  have size : T.card=dimension k m := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr σ).symm.trans (position_card k m)
  let τ := Fintype.equivFinOfCardEq (position_card k m)
  let vec (z : Position k m) (j : Fin (dimension k m)) := (vertex t (T.erase (σ z).val)).eval (N.node j)
  have li : LinearIndependent K vec := by
    have base := projected_independent N T T (Subset.rfl) (τ.symm.trans σ)
    simpa only [Function.comp_def,Equiv.trans_apply,Equiv.symm_apply_apply,vec] using base.comp τ τ.injective
  let b := basisOfLinearIndependentOfCardEqFinrank' vec li (show Fintype.card (Position k m)=
    finrank K (Point (dimension k m) K) by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using position_card k m)
  refine ⟨b.reindex (edgeIndices N hd hk σ),?_⟩
  intro l
  obtain ⟨a,rfl⟩ := (slotEquiv σ).surjective l
  let E := (labelAt k m T σ a).2.1.val
  have sub := face_subset σ a
  have on : (variety N hd hk (labelAt k m T σ a)).On (point N T) :=
    (Coordinate.flatVariety_on ..).mpr (point_mem_flat N size sub)
  refine ⟨on,Coordinate.flatVariety_smooth _ _ _ _ on,?_⟩
  intro j
  change _ ∈ (variety N hd hk (labelAt k m T σ a)).tangent (point N T)
  have tangent : (variety N hd hk (labelAt k m T σ a)).tangent (point N T)=
      (vertexFlat (r:=dimension k m) N E).direction := Coordinate.flatVariety_tangent _ _ _ _ on
  rw [tangent,Basis.reindex_apply]
  have eq : edgeIndices N hd hk σ ⟨a,j⟩=⟨slotEquiv σ a,j⟩ := rfl
  rw [←eq,Equiv.symm_apply_apply]
  simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank']
  apply deletion_mem_direction N size sub
  exact mem_sdiff.mpr ⟨(σ ⟨a,j⟩).property,fun h => (face_mem σ a _).mp h
    (mem_map_of_mem σ.toEmbedding (mem_positions k m a j))⟩

end
end TightJoints.Extremizer
