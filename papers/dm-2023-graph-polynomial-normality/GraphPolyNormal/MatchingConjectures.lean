import GraphPolyNormal.MatchingSharpness

namespace GraphPolyNormal
open Finset SimpleGraph Filter Asymptotics
open scoped Classical Topology
noncomputable section

/-- The endpoints of a maximum matching meet every edge. -/
theorem edge_count_le_order_mul_matching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.edgeFinset.card≤2*Fintype.card V*matchingNumber G := by
  obtain ⟨M,ind,card⟩ := exists_isNIndepSet_indepNum (G:=G.lineGraph)
  let U := M.biUnion (fun e=>e.val.toFinset)
  have end_count : U.card≤M.card*2 := card_biUnion_le_card_mul _ _ _ (by
    rintro ⟨e,_⟩ _
    induction e using Sym2.inductionOn with
    | _ v w=>simpa only [Sym2.toFinset_mk_eq] using (card_le_two (a:=v) (b:=w)))
  have covers : G.edgeFinset⊆U.biUnion (fun v=>G.incidenceFinset v) := by
    intro e he
    let E : G.edgeSet := ⟨e,mem_edgeFinset.mp he⟩
    suffices w : ∃ f∈M, ∃ v∈f.val,v∈e by
      obtain ⟨f,fm,v,vf,ve⟩ := w
      exact mem_biUnion.mpr ⟨v,mem_biUnion.mpr ⟨f,fm,Sym2.mem_toFinset.mpr vf⟩,
        (G.mem_incidenceFinset _ _).mpr ⟨mem_edgeFinset.mp he,ve⟩⟩
    by_contra! no
    have outside : E∉M := by
      intro em
      have witness : ∃ v,v∈e := by induction e using Sym2.inductionOn with | _ v w=>exact ⟨v,Sym2.mem_mk_left ..⟩
      obtain ⟨v,hv⟩ := witness
      exact no E em v hv hv
    have larger : G.lineGraph.IsIndepSet (insert E M : Finset G.edgeSet) := by
      intro f hf g hg ne fg
      obtain ⟨_,v,vf,vg⟩ := lineGraph_adj_iff_exists.mp fg
      rcases mem_insert.mp hf with rfl|fm <;> rcases mem_insert.mp hg with rfl|gm
      · exact ne rfl
      · exact no g gm v vg vf
      · exact no f fm v vf vg
      · exact ind fm gm ne fg
    have bound := larger.card_le_indepNum
    rw [card_insert_of_notMem outside,card] at bound
    omega
  have bound : (U.biUnion (fun v=>G.incidenceFinset v)).card≤U.card*Fintype.card V :=
    card_biUnion_le_card_mul _ _ _ (fun v _=>by
      rw [card_incidenceFinset_eq_degree,←card_neighborFinset_eq_degree]
      exact card_le_univ _)
  calc _ ≤ _ := card_le_card covers
       _ ≤ _ := bound
       _ ≤ (M.card*2)*Fintype.card V := Nat.mul_le_mul_right _ end_count
       _ = _ := by rw [card]; unfold matchingNumber; ring

/-- Hypothesis of Conjecture 3.2 implies that of Conjecture 3.1. -/
theorem dense_implies_linear_matching {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)]
    (G : ∀n,SimpleGraph (V n)) (dense : (fun n=>(Fintype.card (V n):ℝ)^2) =O[atTop]
      (fun n=>((G n).edgeFinset.card:ℝ))) :
    (fun n=>(Fintype.card (V n):ℝ)) =O[atTop] (fun n=>(matchingNumber (G n):ℝ)) := by
  obtain ⟨c,cp,h⟩ := dense.exists_pos
  apply IsBigO.of_bound (2*c)
  filter_upwards [h.bound] with n hn
  simp only [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)] at *
  have edge : ((G n).edgeFinset.card:ℝ)≤2*(Fintype.card (V n):ℝ)*matchingNumber (G n) := by
    exact_mod_cast edge_count_le_order_mul_matching (G n)
  have H := hn.trans (mul_le_mul_of_nonneg_left edge cp.le)
  by_cases zero : Fintype.card (V n)=0
  · simp [zero]; positivity
  · have vpos : (0:ℝ)<Fintype.card (V n) := by exact_mod_cast Nat.pos_of_ne_zero zero
    apply le_of_mul_le_mul_left (a:=(Fintype.card (V n):ℝ)) _ vpos
    nlinarith [H]

end
end GraphPolyNormal
