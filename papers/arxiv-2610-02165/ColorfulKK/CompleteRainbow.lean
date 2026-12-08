import ColorfulKK.CayleyComparison

namespace ColorfulKK.CompleteRainbow
open Finset
open scoped Classical
noncomputable section

private def palette (n : ℕ) : ↥((univ : Finset (Fin n)).powersetCard 2) ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (by simp)

private def key {n : ℕ} (x y : Fin n) (ne : x≠y) : ↥((univ : Finset (Fin n)).powersetCard 2) :=
  ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩⟩

/-- Give each unordered edge of the complete graph its own color. -/
def graph (n : ℕ) : Graph (Fin n) (n.choose 2) where
  color x y := if h : x=y then none else some (palette n (key x y h))
  symm x y := by
    by_cases ne : x=y
    · subst y; rfl
    · simp [ne,Ne.symm ne,key,pair_comm]
  loopless _ := by simp

theorem graph_complete (n : ℕ) : (graph n).Complete := by
  intro x y ne; simp [graph,ne]

theorem all_rainbow (n d : ℕ) :
    (graph n).rainbowCliques d = univ.powersetCard d := by
  ext S
  simp only [Graph.mem_rainbowCliques,mem_powersetCard,subset_univ,true_and,and_iff_left_iff_imp]
  intro _
  refine ⟨fun _ _ _ _ ne => graph_complete n ne,?_⟩
  intro u _ v _ x _ y _ uv xy eq
  simp [graph,key,uv,xy] at eq
  ext z
  simpa only [mem_insert,mem_singleton] using (Finset.ext_iff.mp eq z)

theorem rainbow_counts (n d : ℕ) :
    2*((graph n).cliques 2).card = n*(n-1) ∧ ((graph n).rainbowCliques d).card = n.choose d := by
  refine ⟨?_,by simp [all_rainbow]⟩
  simpa using (graph n).complete_edges (graph_complete n)

/-- The two actual 15-color graphs have normalized rainbow K₆ counts 7/300 and 8/300. -/
theorem fifteen_color_comparison :
    720*(((Cayley.graph 4).rainbowCliques 6).card:ℝ)/(2*((Cayley.graph 4).cliques 2).card)^3=7/300 ∧
    720*(((graph 6).rainbowCliques 6).card:ℝ)/(2*((graph 6).cliques 2).card)^3=8/300 := by
  obtain ⟨e,_,t⟩ := Cayley.graph_counts 4
  obtain ⟨f,u⟩ := rainbow_counts 6 6
  norm_num at e t f u
  have e' : ((Cayley.graph 4).cliques 2).card=120 := by omega
  have t' : ((Cayley.graph 4).rainbowCliques 6).card=448 := by omega
  have f' : ((graph 6).cliques 2).card=15 := by omega
  norm_num [e',t',f',u]

end
end ColorfulKK.CompleteRainbow
