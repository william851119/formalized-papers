import ColorfulKK.ColorRefinement

namespace ColorfulKK.ColorSizes
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

omit [DecidableEq V] in
theorem color_partition : (G.cliques 2).card=∑c,(G.colorEdges c).card := by
  have unique (S : Finset V) (h : S∈G.cliques 2) : ∃! c,S∈G.colorEdges c := by
    obtain ⟨x,y,diff,s⟩ := card_eq_two.mp (G.mem_cliques.mp h).1
    subst S
    have live := (G.mem_cliques.mp h).2.1 x (mem_insert_self ..) y (by simp) diff
    obtain ⟨c,col⟩ := Option.isSome_iff_exists.mp live
    refine ⟨c,mem_filter.mpr ⟨h,x,mem_insert_self ..,y,by simp,col⟩,?_⟩
    rintro i m
    obtain ⟨_,u,hu,v,hv,tag⟩ := mem_filter.mp m
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      first | (simp [G.loopless] at tag) | exact Option.some.inj (tag.symm.trans col) | exact Option.some.inj ((tag.symm.trans (G.symm ..)).trans col)
  have h : univ.biUnion G.colorEdges=G.cliques 2 := by
    ext S
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨_,mem⟩=>(mem_filter.mp mem).1,fun mem=>(unique S mem).exists⟩
  rw [←h,card_biUnion]
  intro c _ d _ diff
  apply disjoint_left.mpr
  intro S hc hd
  exact diff ((unique S (mem_filter.mp hc).1).unique hc hd)

theorem printed_refinement (hr : 3≤r) (u v : Fin r) (uv : u≠v)
    (order : (G.colorEdges v).card≤(G.colorEdges u).card)
    (_first : (G.cliques 2).card≤3*(G.colorEdges u).card)
    (second : (G.cliques 2).card≤(G.colorEdges u).card+2*(G.colorEdges v).card) :
    (r:ℝ)*((G.cliques 3).card:ℝ)^2≤6*((r:ℝ)-2)*((G.colorEdges u).card:ℝ)*((G.colorEdges v).card:ℝ)*
       (∑c∈(univ.erase u).erase v,(G.colorEdges c).card:ℕ) := by
  let m (i : Fin r) := (G.colorEdges i).card
  have rest : (∑c∈(univ.erase u).erase v,m c)+m v+m u=(G.cliques 2).card := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm uv,mem_univ _⟩),sum_erase_add _ _ (mem_univ _),color_partition G]
  have small : ∑c∈(univ.erase u).erase v,m c≤m v := by
    change (G.cliques 2).card≤m u+2*m v at second
    omega
  obtain ⟨s,t,w⟩ := group_counts G u v uv
  have h := section7_1_refinement G hr u v uv (by rw [s,w]; exact small.trans order) (by rw [t,w]; exact small)
  rwa [s,t,w] at h

end
end ColorfulKK.ColorSizes
