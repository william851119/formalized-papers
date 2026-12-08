import EdgeInducibility.IteratedCopies

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

private def picked (S : Finset V) (p : S→W) : Finset (V×W) := univ.image (fun v:S=>(v.val,p v))

omit [Fintype V] [Fintype W] in
private theorem projected (S : Finset V) (p : S→W) : (picked S p).image Prod.fst=S := by
  ext v
  simp [picked,image_image]

private def pickedIso (G : LocalGraph V) (H : LocalGraph W) (σ : V×W→Bool≃Bool) (S : Finset V) (p : S→W) :
    (G.restrict S).Iso ((G.lexProduct H σ).restrict (picked S p)) := by
  let coord (v : S) : picked S p := ⟨(v.val,p v),mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective coord := by
    refine ⟨fun _ _ eq=>Subtype.ext (congrArg (fun z : picked S p=>z.val.1) eq),?_⟩
    intro x
    obtain ⟨v,_,eq⟩ := mem_image.mp x.prop
    exact ⟨v,Subtype.ext eq⟩
  refine ⟨Equiv.ofBijective coord bij,fun _=>Equiv.refl _,?_⟩
  intro x y i j
  by_cases same : x=y
  · subst y
    rw [LocalGraph.loopless,LocalGraph.loopless]
  · have diff : x.val≠y.val := fun h=>same (Subtype.ext h)
    simp [coord,restrict,clone,lexProduct,substitute,diff]

private abbrev Selections (L : LocalGraph U) (G : LocalGraph V) (W : Type*) [Fintype W] :=
  Σ S : L.copySets G, S.val→W

private def outerSet {L : LocalGraph U} {G : LocalGraph V} (b : Selections L G W) := picked b.1.val b.2

private theorem outerSet_injective (L : LocalGraph U) (G : LocalGraph V) :
    Function.Injective (outerSet (L:=L) (G:=G) (W:=W)) := by
  rintro ⟨S,p⟩ ⟨T,q⟩ eq
  have proj := congrArg (fun b : Finset (V×W)=>b.image Prod.fst) eq
  change (picked S.val p).image Prod.fst=(picked T.val q).image Prod.fst at proj
  simp only [projected] at proj
  have h : S=T := Subtype.ext proj
  subst T
  change picked S.val p=picked S.val q at eq
  have same : p=q := by
    funext x
    have mem := eq ▸ (show (x.val,p x)∈picked S.val p from mem_image.mpr ⟨x,mem_univ _,rfl⟩)
    obtain ⟨v,_,hv⟩ := mem_image.mp mem
    have ex : v=x := Subtype.ext (congrArg Prod.fst hv)
    subst v
    exact (congrArg Prod.snd hv).symm
  cases same
  rfl

private theorem srcCard (L : LocalGraph U) (K : LocalGraph V) (S : L.copySets K) : S.val.card=Fintype.card U := by
  obtain ⟨e⟩ := mem_copySets.mp S.prop
  simpa using Fintype.card_congr e.vertex.symm

/-- Iteration with a different outer template. Count all transverse copies
and all copies confined to one cluster; their projections distinguish them. -/
theorem template_copies (L : LocalGraph U) (G : LocalGraph V) (H : LocalGraph W)
    (σ : V×W→Bool≃Bool) (hk : 2≤Fintype.card U) :
    L.copies G*(Fintype.card W)^Fintype.card U+Fintype.card V*L.copies H≤L.copies (G.lexProduct H σ) := by
  let f : (Selections L G W) ⊕ (V×L.copySets H) → L.copySets (G.lexProduct H σ) :=
    Sum.elim (fun b=>⟨outerSet b,by
      obtain ⟨e⟩ := mem_copySets.mp b.1.prop
      exact mem_copySets.mpr ⟨e.trans (pickedIso G H σ b.1.val b.2)⟩⟩)
    (fun b=>⟨within b.1 b.2.val,by
      obtain ⟨e⟩ := mem_copySets.mp b.2.prop
      exact mem_copySets.mpr ⟨e.trans (withinIso G H σ b.1 b.2.val)⟩⟩)
  have different (b : Selections L G W) (v : V) (S : Finset W) : outerSet b≠within v S := by
    intro eq
    have proj : b.1.val ⊆ {v} := by
      rw [←projected b.1.val b.2]
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have mem : y∈within v S := eq ▸ hy
      exact (mem_product.mp mem).1
    have impossible := card_le_card proj
    rw [srcCard L G b.1,card_singleton] at impossible
    omega
  have inj : Function.Injective f := by
    intro u v eq
    have sets := congrArg Subtype.val eq
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (outerSet_injective L G sets)
      | inr b => exact (different a b.1 b.2.val sets).elim
    | inr a =>
      cases v with
      | inl b => exact (different b a.1 a.2.val sets.symm).elim
      | inr b =>
        change within a.1 a.2.val=within b.1 b.2.val at sets
        obtain ⟨w,hw⟩ := card_pos.mp (show 0<a.2.val.card by rw [srcCard L H a.2]; omega)
        have mem : (a.1,w)∈within b.1 b.2.val := sets ▸ (show (a.1,w)∈within a.1 a.2.val by simp [within,hw])
        have tag : a.1=b.1 := mem_singleton.mp (mem_product.mp mem).1
        congr 1
        refine Prod.ext tag (Subtype.ext (Finset.ext (fun x=>?_)))
        have h := Finset.ext_iff.mp sets (a.1,x)
        simpa only [within,mem_product,mem_singleton,true_and,tag] using h
  have selCard : Fintype.card (Selections L G W)=L.copies G*(Fintype.card W)^Fintype.card U := by
    simp only [Selections,Fintype.card_sigma,Fintype.card_pi,prod_const,card_univ,Fintype.card_coe,srcCard L G,
      sum_const,nsmul_eq_mul,copies]
    rfl
  simpa only [Fintype.card_sum,selCard,Fintype.card_prod,Fintype.card_coe,copies] using Fintype.card_le_of_injective f inj

end
end EdgeInducibility.LocalGraph
