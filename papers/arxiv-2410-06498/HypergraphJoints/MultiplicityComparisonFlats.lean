import HypergraphJoints.PartitionFlats
import HypergraphJoints.MultiplicityComparison
import HypergraphJoints.ComplementCover
import TightJoints.VarietyMultiplicity
import TightJoints.SetTheory.CoordinateFlat

namespace HypergraphJoints.Pattern.Configuration
open Frames Finset Function Module TightJoints.SetTheory.Coordinate
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] {H : Pattern d r} {L : Fin r → Type*}
    [∀i,Fintype (L i)] (C : Configuration K H P L) (p : P)

def asVariety (v : Σ i,L i) :=
  flatVariety (C.flat v.1 v.2) (C.flat_nonempty v.1 v.2) (C.flat_dimension v.1 v.2)

omit [∀i,Fintype (L i)] in
private theorem chart_ordinary (E : Finset (Σ i,L i)) (axis : Fin d→E)
    (counts : ∀v : E,(block axis v).card=H.dim v.val.1) :
    HasChart (block axis) (fun v : E=>C.flat v.val.1 v.val.2) (C.point p) ↔
      TightJoints.Varieties.IsJoint C.asVariety (C.point p) E := by
  let slot (v : E) := {j : Fin d // axis j=v}
  have dim (v : E) : Fintype.card (slot v)=(C.asVariety v.val).dim := by
    rw [show Fintype.card (slot v)=(block axis v).card by simp [slot,block,Fintype.card_subtype]]
    exact counts v
  let g (v : E) : Fin (C.asVariety v.val).dim ≃ slot v := (Fintype.equivFinOfCardEq (dim v)).symm
  let ord : (Σ v : E,Fin (C.asVariety v.val).dim) ≃ Fin d :=
    (Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv axis)
  have fiber (v : E) (j : Fin (C.asVariety v.val).dim) : axis (ord ⟨v,j⟩)=v := (g v j).prop
  rw [chart_iff (dims:=fun v=>(C.flat_dimension _ _).trans (counts v).symm)]
  constructor
  · rintro ⟨inside,vec,ind,dirs⟩
    let B := basisOfPiSpaceOfLinearIndependent ind
    refine ⟨B.reindex ord.symm,fun v=>?_⟩
    have atPoint : (C.asVariety v.val).On (C.point p) := (flatVariety_on _ _ _ _).mpr (inside v)
    refine ⟨atPoint,flatVariety_smooth _ _ _ _ _,fun j=>?_⟩
    rw [asVariety,flatVariety_tangent _ _ _ _ atPoint,Basis.coe_reindex]
    change B (ord ⟨v,j⟩)∈_
    simpa only [B,coe_basisOfPiSpaceOfLinearIndependent] using
      dirs v (ord ⟨v,j⟩) (mem_filter.mpr ⟨mem_univ _,fiber v j⟩)
  · rintro ⟨B,good⟩
    let B' := B.reindex ord
    refine ⟨fun v=>(flatVariety_on _ _ _ _).mp (good v).choose,B',B'.linearIndependent,?_⟩
    intro v j inside
    obtain ⟨⟨v',t⟩,rfl⟩ := ord.surjective j
    have eq := (fiber v' t).symm.trans (mem_filter.mp inside).2
    subst v
    obtain ⟨atPoint,_,dir⟩ := good v'
    have h := dir t
    rw [asVariety,flatVariety_tangent _ _ _ _ atPoint] at h
    simpa only [B',Basis.coe_reindex,comp_apply,Equiv.symm_apply_apply] using h

omit [∀i,Fintype (L i)] in
private theorem size_mask (e : H.Edge) : ((H.vertices e)ᶜ).card=H.dim e.1 := H.maskSize e

omit [∀i,Fintype (L i)] in
private theorem forms_ordinary (a : Fin d→H.Edge)
    (partition : ∀e j,j∈(H.vertices e)ᶜ ↔ a j=e)
    (E : Finset (Σ i,L i)) (T : H.Tuple L) (g : H.Edge ≃ E)
    (labels : ∀e,(g e).val=⟨e.1,T e⟩) :
    H.Forms L C.flat (C.point p) T ↔ TightJoints.Varieties.IsJoint C.asVariety (C.point p) E := by
  let axis : Fin d→E := g ∘ a
  have sets (e : H.Edge) : block axis (g e)=(H.vertices e)ᶜ := by
    ext j
    simp [block,axis,partition]
  have sizes (v : E) : (block axis v).card=H.dim v.val.1 := by
    obtain ⟨e,rfl⟩ := g.surjective v
    rw [sets,labels]; exact size_mask _
  have flatEq (e : H.Edge) : C.flat (g e).val.1 (g e).val.2 = C.flat e.1 (T e) :=
    congrArg (fun x : Σ i,L i=>C.flat x.1 x.2) (labels e)
  rw [←C.chart_ordinary p E axis sizes,forms_iff]
  apply exists_congr
  intro A
  apply and_congr_right
  intro _
  constructor
  · intro h v
    obtain ⟨e,rfl⟩ := g.surjective v
    simp only [flatEq,sets]
    exact h e
  · intro h e
    have hh := h (g e)
    simp only [flatEq,sets] at hh
    exact hh

omit [∀i,Fintype (L i)] in
private theorem witness_counts (T : C.Witness p) (i : Fin r) :
    ((C.unorderedWitness p T).filter (fun l=>l.1=i)).card=Fintype.card (H.Class i) := by
  rw [unorderedWitness,filter_sigma,card_sigma,sum_eq_single i]
  · simp [card_image_of_injective _ (T.property.color_injective H L i)]
  · intro j _ ne
    simp [ne]
  · simp

private def labeledTuple (T : H.Tuple L) (e : H.Edge) : Σ i,L i := ⟨e.1,T e⟩

omit [∀i,Fintype (L i)] in
private theorem witness_bijection (T : C.Witness p) :
    ∃ g : H.Edge ≃ C.unorderedWitness p T, ∀ e,(g e).val=labeledTuple T.val e := by
  let f (e : H.Edge) : C.unorderedWitness p T :=
    ⟨labeledTuple T.val e,(C.mem_unorderedWitness p T e.1 (T.val e)).mpr ⟨e.2,rfl⟩⟩
  have inj : Injective f := by
    rintro ⟨i,e⟩ ⟨j,e'⟩ h
    have eq := congrArg Subtype.val h
    have hcolor : i=j := congrArg Sigma.fst eq
    subst j
    have same : T.val ⟨i,e⟩=T.val ⟨i,e'⟩ := sigma_mk_injective eq
    exact congrArg (Sigma.mk i) (T.property.color_injective H L i same)
  have surj : Surjective f := by
    rintro ⟨⟨i,l⟩,has⟩
    obtain ⟨e,eq⟩ := (C.mem_unorderedWitness p T i l).mp has
    exact ⟨⟨i,e⟩,Subtype.ext (congrArg (Sigma.mk i) eq)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun _=>rfl⟩

private def colorFiber (E : Finset (Σ i,L i)) (i : Fin r) :
    {v : E // v.val.1=i} ≃ (E.filter (fun v=>v.1=i)) where
  toFun v := ⟨v.val.val,mem_filter.mpr ⟨v.val.prop,v.prop⟩⟩
  invFun v := ⟨⟨v.val,(mem_filter.mp v.prop).1⟩,(mem_filter.mp v.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀i,Fintype (L i)] in
private theorem edge_bijection (E : Finset (Σ i,L i))
    (counts : ∀ i,(E.filter (fun v=>v.1=i)).card=Fintype.card (H.Class i)) :
    ∃ (T : H.Tuple L) (g : H.Edge ≃ E), ∀ e,(g e).val=labeledTuple T e := by
  let color (v : E) := v.val.1
  let iso (i : Fin r) : H.Class i ≃ {v:E // color v=i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (colorFiber E i)]
    exact (counts i).symm.trans (Fintype.card_coe _).symm)
  let g := (Equiv.sigmaCongrRight iso).trans (Equiv.sigmaFiberEquiv color)
  have same (e : H.Edge) : (g e).val.1=e.1 := (iso e.1 e.2).prop
  let T (e : H.Edge) : L e.1 := (same e) ▸ (g e).val.2
  refine ⟨T,g,fun e=>?_⟩
  apply Sigma.ext (same e)
  dsimp [labeledTuple,T]
  exact (eqRec_heq _ _).symm

/-- When the complementary blocks partition the axes, the unordered witnessing
tuples are exactly the transverse choices from the ordinary multijoints theorem. -/
theorem unorderedEdges_eq_edgesAt (a : Fin d→H.Edge)
    (partition : ∀e j,j∈(H.vertices e)ᶜ ↔ a j=e) :
    C.unorderedEdges p=TightJoints.Varieties.edgesAt C.asVariety Sigma.fst
      (fun i=>Fintype.card (H.Class i)) (C.point p) := by
  ext E
  rw [TightJoints.Varieties.mem_edgesAt,unorderedEdges,mem_image]
  constructor
  · rintro ⟨T,_,rfl⟩
    obtain ⟨g,eq⟩ := C.witness_bijection p T
    exact ⟨(C.forms_ordinary p a partition _ T.val g eq).mp T.prop,C.witness_counts p T⟩
  · rintro ⟨joint,counts⟩
    obtain ⟨T,g,labels⟩ := edge_bijection E counts
    let T' : C.Witness p := ⟨T,(C.forms_ordinary p a partition E T g labels).mpr joint⟩
    refine ⟨T',mem_univ _,?_⟩
    ext ⟨i,l⟩
    rw [C.mem_unorderedWitness]
    constructor
    · rintro ⟨e,rfl⟩
      change labeledTuple T ⟨i,e⟩∈E
      rw [←labels]
      exact (g ⟨i,e⟩).prop
    · intro has
      obtain ⟨⟨j,e⟩,eq⟩ := g.surjective ⟨⟨i,l⟩,has⟩
      have he := (labels ⟨j,e⟩).symm.trans (congrArg Subtype.val eq)
      have hi : j=i := congrArg Sigma.fst he
      subst j
      exact ⟨e,sigma_mk_injective he⟩

variable (a : Fin d→H.Edge) (partition : ∀e j,j∈(H.vertices e)ᶜ ↔ a j=e)

include partition in
private theorem partition_many (hd : 0<d) : 1<Fintype.card H.Edge := by
  let e := a ⟨0,hd⟩
  have size := H.uniform e.1 e.2.val e.2.prop
  have proper := H.dim_lt e.1
  obtain ⟨j,mem⟩ := card_pos.mp (show 0<(H.vertices e).card by
    change 0<e.2.val.card; omega)
  exact Fintype.one_lt_card_iff.mpr ⟨a j,e,fun eq=>(mem_compl.mp ((partition e j).mpr eq)) mem⟩

include partition in
theorem ordinary_weight_covers (hd : 0<d) :
    H.Covers (fun _=>((Fintype.card H.Edge:ℝ)-1)⁻¹) := by
  have pos : (1:ℝ)<Fintype.card H.Edge := by exact_mod_cast partition_many a partition hd
  refine ⟨fun _=>inv_nonneg.mpr (by linarith),fun j=>?_⟩
  have mem (e : H.Edge) : j∈H.vertices e ↔ a j≠e := by
    simpa only [mem_compl,not_not] using (partition e j).not
  have filter : univ.filter (fun e : H.Edge=>j∈H.vertices e)=univ.erase (a j) := by
    ext e
    simp [mem,ne_comm]
  rw [load,←sum_filter,filter,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Nat.cast_sub (Nat.le_of_lt (partition_many a partition hd)),Nat.cast_one,
    mul_inv_cancel₀ (sub_pos.mpr pos).ne']

include partition in
theorem ordinary_edges_live : Nonempty (TightJoints.Varieties.edgesAt C.asVariety Sigma.fst
    (fun i=>Fintype.card (H.Class i)) (C.point p)) := by
  rw [←C.unorderedEdges_eq_edgesAt p a partition]
  infer_instance

/-- The remark after Definition 1.13 on the actual labeled affine varieties.
Here s is the sum of the color-class sizes, equivalently the number of edges. -/
theorem ordinary_multiplicity_comparison (hd : 0<d) :
    C.multiplicity (ordinary_weight_covers a partition hd) p =
      (@TightJoints.Multiplicity.entropyMultiplicity (Σ i,L i) _
        (TightJoints.Varieties.edgesAt C.asVariety Sigma.fst (fun i=>Fintype.card (H.Class i)) (C.point p))
        (C.ordinary_edges_live p a partition) (Fintype.card H.Edge))^
      ((Fintype.card H.Edge:ℝ)/((Fintype.card H.Edge:ℝ)-1)) := by
  have same := C.unorderedEdges_eq_edgesAt p a partition
  letI := C.ordinary_edges_live p a partition
  have res := C.multiplicity_comparison p (ordinary_weight_covers a partition hd)
    (partition_many a partition hd) (fun _=>rfl)
  convert res using 2
  congr
  exact same.symm

end
end HypergraphJoints.Pattern.Configuration
