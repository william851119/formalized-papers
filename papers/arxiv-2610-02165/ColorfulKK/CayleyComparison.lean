import ColorfulKK.CayleyGraph
import ColorfulKK.RainbowFamilies
import ColorfulKK.PlaneTriangles

namespace ColorfulKK.Cayley
open Finset
open scoped Classical
noncomputable section

theorem graph_complete (k : ℕ) : (graph k).Complete := by
  intro a b ne; simp [graph,ne]

theorem graphical_rainbow (k : ℕ) (d : ℕ) :
    (graph k).rainbowCliques d = cliques (Space k) d := by
  ext S
  rw [Graph.mem_rainbowCliques,mem_cliques,rainbow_colors]
  apply and_congr_right
  intro _
  have inside {a b : Space k} (ha : a∈S) (hb : b∈S) (ne : a≠b) :
      ({a,b} : Finset (Space k)) ∈ S.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne⟩
  constructor
  · intro h E he F hf eq
    obtain ⟨eSub,eCard⟩ := mem_powersetCard.mp he
    obtain ⟨fSub,fCard⟩ := mem_powersetCard.mp hf
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp eCard
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp fCard
    rw [edgeColor_pair ab,edgeColor_pair xy] at eq
    have same := h.2 a (eSub (by simp)) b (eSub (by simp)) x (fSub (by simp)) y (fSub (by simp)) ab xy eq
    ext z
    simpa only [mem_insert,mem_singleton] using (Finset.ext_iff.mp same z)
  · intro h
    refine ⟨fun _ _ _ _ ne => graph_complete k ne,?_⟩
    intro u hu v hv x hx y hy uv xy eq
    rw [←edgeColor_pair uv,←edgeColor_pair xy] at eq
    have same := h (inside hu hv uv) (inside hx hy xy) eq
    ext z
    simpa only [mem_insert,mem_singleton] using (Finset.ext_iff.mp same z)

theorem graph_counts (k : ℕ) :
    let n := 2^k
    2*((graph k).cliques 2).card = n*(n-1) ∧
    24*((graph k).rainbowCliques 4).card = n*(n-1)*(n-2)*(n-4) ∧
    720*((graph k).rainbowCliques 6).card = n*(n-1)*(n-2)*(n-4)*(n-8)*(n-15) := by
  refine ⟨?_,?_⟩
  · simpa only [space_card] using (graph k).complete_edges (graph_complete k)
  · simpa only [graphical_rainbow] using (rainbow_counts k).2

/-- Open Question 7.4, comparing graphs with the same edge count. -/
def question7_4 : Prop :=
  ∃ K, ∀ k≥K, ∀ n (G : Graph (Fin n) (2^k-1)),
    (G.cliques 2).card = ((graph k).cliques 2).card →
    (G.rainbowCliques 4).card ≤ ((graph k).rainbowCliques 4).card ∧
    (G.rainbowCliques 6).card ≤ ((graph k).rainbowCliques 6).card

end
end ColorfulKK.Cayley

namespace ColorfulKK
/-- Question 7.3 asks for this infimum over the admissible coefficients. -/
noncomputable def question7_3 : ℝ := sInf {C : ℝ | ∀ n (G : Graph (Fin n) 4),
  ((G.cliques 4).card:ℝ) ≤ C*((G.cliques 2).card:ℝ)^2}
end ColorfulKK
