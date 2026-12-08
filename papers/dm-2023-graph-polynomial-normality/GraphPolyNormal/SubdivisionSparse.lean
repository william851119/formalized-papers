import GraphPolyNormal.Subdivision
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace GraphPolyNormal.Subdivision
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem forest_leaf {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) (acy : H.IsAcyclic) :
    ∃x:W,∀a b,H.Adj x a→H.Adj x b→a=b := by
  classical
  cases subsingleton_or_nontrivial W with
  | inl h=>exact ⟨Classical.choice ‹Nonempty W›,fun _ _ _ _=>h.elim ..⟩
  | inr nt=>
    obtain ⟨T,hT,_,tree⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic (show H≤⊤ from le_top) acy
    obtain ⟨x,deg⟩ := tree.exists_vert_degree_one_of_nontrivial
    obtain ⟨w,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp deg
    exact ⟨x,fun a b ha hb=>(un a (hT ha)).trans (un b (hT hb)).symm⟩

theorem sparse (G : SimpleGraph V) (forest : G.IsAcyclic) (S : Finset (V ⊕ ↥G.edgeSet)) (ne : S.Nonempty) :
    ∃v∈S,(S.filter ((graph G).Adj v)).card≤1 := by
  classical
  by_contra! large
  have newFull (e : ↥G.edgeSet) (old : Sum.inr e∈S) (v : V) (mem:v∈e.val) : Sum.inl v∈S := by
    obtain ⟨x,hx,y,hy,xy⟩:=one_lt_card.mp (large _ old)
    obtain ⟨xs,ex⟩:=mem_filter.mp hx
    obtain ⟨ys,ey⟩:=mem_filter.mp hy
    cases x with
    | inr f=>exact False.elim ex
    | inl a=>
      cases y with
      | inr f=>exact False.elim ey
      | inl b=>
        have diff : a≠b := fun eq=>xy (congrArg Sum.inl eq)
        have pair := (Sym2.mem_and_mem_iff diff).mp ⟨ex,ey⟩
        rw [pair,Sym2.mem_iff] at mem
        exact mem.elim (fun h=>h ▸ xs) (fun h=>h ▸ ys)
  let W : Set V := {v | Sum.inl v∈S}
  have inhabited : Nonempty W := by
    obtain ⟨x,hx⟩:=ne
    cases x with
    | inl a=>exact ⟨a,hx⟩
    | inr e=>
      obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective e.val
      have pair : s(a,b)=e.val := h
      exact ⟨a,newFull e hx a (pair ▸ Sym2.mem_mk_left a b)⟩
  obtain ⟨v,leaf⟩:=forest_leaf (G.induce W) (forest.induce W)
  obtain ⟨x,hx,y,hy,xy⟩:=one_lt_card.mp (large (Sum.inl v.val) v.prop)
  obtain ⟨xs,ex⟩:=mem_filter.mp hx
  obtain ⟨ys,ey⟩:=mem_filter.mp hy
  cases x with
  | inl _=>exact False.elim ex
  | inr e=>
    cases y with
    | inl _=>exact False.elim ey
    | inr f=>
      change v.val∈e.val at ex
      change v.val∈f.val at ey
      let a : W := ⟨(Sym2.Mem.other ex),newFull e xs _ (Sym2.other_mem ex)⟩
      let b : W := ⟨(Sym2.Mem.other ey),newFull f ys _ (Sym2.other_mem ey)⟩
      have adjA : (G.induce W).Adj v a := by
        change s(v.val,(Sym2.Mem.other ex))∈G.edgeSet
        rw [Sym2.other_spec]; exact e.prop
      have adjB : (G.induce W).Adj v b := by
        change s(v.val,(Sym2.Mem.other ey))∈G.edgeSet
        rw [Sym2.other_spec]; exact f.prop
      have eq : (Sym2.Mem.other ex)=(Sym2.Mem.other ey) := congrArg Subtype.val (leaf a b adjA adjB)
      apply xy; congr 1; apply Subtype.ext
      rw [←Sym2.other_spec ex,←Sym2.other_spec ey,eq]

end
end GraphPolyNormal.Subdivision
