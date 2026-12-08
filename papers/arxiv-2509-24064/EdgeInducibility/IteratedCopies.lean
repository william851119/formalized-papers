import EdgeInducibility.LocalRelabel
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

private def transversal (f : V→W) : Finset (V×W) := univ.filter (fun x=>x.2=f x.1)
def within (v : V) (S : Finset W) : Finset (V×W) := {v} ×ˢ S

private theorem transversal_mem (L : LocalGraph V) (H : LocalGraph W) (σ : V×W→Bool ≃ Bool) (f : V→W) :
    transversal f∈L.copySets (L.lexProduct H σ) := by
  let e : V ≃ transversal f := {
    toFun := fun v=>⟨(v,f v),by simp [transversal]⟩
    invFun := fun v=>v.val.1
    left_inv := fun _=>rfl
    right_inv := by
      rintro ⟨⟨v,w⟩,h⟩
      exact Subtype.ext (Prod.ext rfl (mem_filter.mp h).2.symm) }
  apply mem_copySets.mpr
  refine ⟨⟨e,fun _=>Equiv.refl _,?_⟩⟩
  intro u v i j
  by_cases eq : u=v
  · subst v
    rw [L.loopless,LocalGraph.loopless]
  · simp [e,restrict,lexProduct,substitute,clone,eq]

def withinIso (L : LocalGraph V) (H : LocalGraph W) (σ : V×W→Bool ≃ Bool) (v : V) (S : Finset W) :
    (H.restrict S).Iso ((L.lexProduct H σ).restrict (within v S)) where
  vertex := {
    toFun := fun x=>⟨(v,x.val),by simp [within,x.prop]⟩
    invFun := fun x=>⟨x.val.2,(mem_product.mp x.prop).2⟩
    left_inv := fun _=>rfl
    right_inv := fun x=>Subtype.ext (Prod.ext (mem_singleton.mp (mem_product.mp x.prop).1).symm rfl) }
  signs x := (σ (v,x.val)).symm
  preserves x y i j := by
    change H.mult (x.val,i) (y.val,j)= if v=v then
      H.mult (x.val,σ (v,x.val) ((σ (v,x.val)).symm i)) (y.val,σ (v,y.val) ((σ (v,y.val)).symm j))
      else L.mult (v,(σ (v,x.val)).symm i) (v,(σ (v,y.val)).symm j)
    simp

private theorem within_mem (L : LocalGraph V) (H : LocalGraph W) (σ : V×W→Bool ≃ Bool)
    (v : V) (S : L.copySets H) : within v S.val ∈ L.copySets (L.lexProduct H σ) := by
  obtain ⟨e⟩ := mem_copySets.mp S.prop
  exact mem_copySets.mpr ⟨e.trans (withinIso L H σ v S.val)⟩

/-- At every iteration one can either take one vertex from each of the outer
clusters, or take a complete inner copy in one cluster. -/
theorem lex_copies (L : LocalGraph V) (H : LocalGraph W) (σ : V×W→Bool ≃ Bool) (hk : 2≤Fintype.card V) :
    (Fintype.card W)^(Fintype.card V)+Fintype.card V*L.copies H ≤ L.copies (L.lexProduct H σ) := by
  let f : (V→W) ⊕ (V×L.copySets H) → L.copySets (L.lexProduct H σ) := Sum.elim
    (fun a=>⟨transversal a,transversal_mem L H σ a⟩) (fun b=>⟨within b.1 b.2.val,within_mem L H σ b.1 b.2⟩)
  have different (a : V→W) (v : V) (S : Finset W) : transversal a≠within v S := by
    intro h
    obtain ⟨x,ne⟩ := Fintype.exists_ne_of_one_lt_card hk v
    have mem : (x,a x)∈transversal a := by simp [transversal]
    rw [h] at mem
    exact ne (mem_singleton.mp (mem_product.mp mem).1)
  have inj : Function.Injective f := by
    intro u v eq
    have sets := congrArg Subtype.val eq
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        change transversal a=transversal b at sets
        congr 1
        funext x
        have mem : (x,a x)∈transversal b := sets ▸ (show (x,a x)∈transversal a by simp [transversal])
        exact (mem_filter.mp mem).2
      | inr b => exact (different a b.1 b.2.val sets).elim
    | inr a =>
      cases v with
      | inl b => exact (different b a.1 a.2.val sets.symm).elim
      | inr b =>
        change within a.1 a.2.val=within b.1 b.2.val at sets
        obtain ⟨iso⟩ := mem_copySets.mp a.2.prop
        have card : a.2.val.card=Fintype.card V := by simpa using Fintype.card_congr iso.vertex.symm
        obtain ⟨w,hw⟩ := card_pos.mp (show 0<a.2.val.card by omega)
        have mem : (a.1,w)∈within b.1 b.2.val := sets ▸ (show (a.1,w)∈within a.1 a.2.val by simp [within,hw])
        have tag : a.1=b.1 := mem_singleton.mp (mem_product.mp mem).1
        congr 1
        refine Prod.ext tag (Subtype.ext (Finset.ext (fun x=>?_)))
        have h := Finset.ext_iff.mp sets (a.1,x)
        simpa only [within,mem_product,mem_singleton,true_and,tag] using h
  have cardFun : Fintype.card (V→W)=(Fintype.card W)^(Fintype.card V) := by
    simp only [Fintype.card_pi,prod_const,card_univ]
  simpa only [Fintype.card_sum,cardFun,Fintype.card_prod,Fintype.card_coe,copies]
    using Fintype.card_le_of_injective f inj

theorem iterated_recurrence (L : LocalGraph V) (cyc : L.Acyclic) (hk : 2≤Fintype.card V) (n : ℕ) :
    n^(Fintype.card V)+Fintype.card V*L.extremum n true ≤ L.extremum (Fintype.card V*n) true := by
  obtain ⟨H,acyc,eq⟩ := L.extremum_attained n true
  obtain ⟨σ,acyclic⟩ := acyclic_lexProduct L H cyc (acyc rfl)
  have h := (lex_copies L H σ hk).trans (L.count_le_extremum_card true _ (fun _=>acyclic))
  simpa only [Fintype.card_prod,Fintype.card_fin,eq] using h

end
end EdgeInducibility.LocalGraph
