import EvenDegeneracy.Stars.InitialRevelation

namespace EvenDegeneracy.Random
open Finset SimpleGraph CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def relabelPair (e : V ≃ W) : Pair V ≃ Pair W where
  toFun a := ⟨a.val.map e,fun h=>a.prop ((Sym2.isDiag_map e.injective).mp h)⟩
  invFun a := ⟨a.val.map e.symm,fun h=>a.prop ((Sym2.isDiag_map e.symm.injective).mp h)⟩
  left_inv a := by apply Subtype.ext; simp [Sym2.map_map]
  right_inv a := by apply Subtype.ext; simp [Sym2.map_map]

theorem relabel_graphLaw (e : V ≃ W) (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    push (graphLaw V p hp hq) e.simpleGraph=graphLaw W p hp hq := by
  unfold graphLaw
  rw [←iid_relabel (relabelPair e) hp hq,push_comp,push_comp]
  congr 1
  funext x
  ext a b
  by_cases eq : a=b
  · subst b; simp
  · let f := pair a b eq
    let f' := (relabelPair e).symm f
    change f'.val∈(decode x).edgeSet ↔ f.val∈(decode (fun i=>x ((relabelPair e).symm i))).edgeSet
    rw [decode_edge,decode_edge]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem relabel_neighborCount (e : V≃W) (G : SimpleGraph V) (S : Finset V) (v : V) :
    neighborCount (e.simpleGraph G) (S.map e.toEmbedding) (e v)=neighborCount G S v := by
  unfold neighborCount
  rw [filter_map,card_map]
  congr 1
  ext u
  simp

omit [Fintype V] [Fintype W] in
private theorem elimination_relabel (e : V≃W) {G : SimpleGraph V} {S T : Finset V} (h : Eliminates G S T) :
    Eliminates (e.simpleGraph G) (S.map e.toEmbedding) (T.map e.toEmbedding) := by
  induction h with
  | refl => exact .refl _
  | step v mem even _ ih =>
    apply Eliminates.step (e v) (mem_map.mpr ⟨v,mem,rfl⟩)
    · rwa [relabel_neighborCount]
    · simpa only [map_erase,Equiv.toEmbedding_apply] using ih

private theorem degenerate_map (e : V≃W) {H : SimpleGraph V} :
    EvenDegenerate H → EvenDegenerate (e.simpleGraph H) := by
  rintro ⟨T,ht,h⟩
  exact ⟨T.map e.toEmbedding,by simpa using ht,by simpa only [map_univ_equiv] using elimination_relabel e h⟩

theorem relabel_evenDegenerate (e : V≃W) (G : SimpleGraph V) :
    EvenDegenerate (e.simpleGraph G) ↔ EvenDegenerate G := by
  exact ⟨fun h=>by simpa only [←Equiv.symm_simpleGraph,Equiv.symm_apply_apply] using degenerate_map e.symm h,degenerate_map e⟩

omit [DecidableEq V] in
private theorem revealed_iff (A : Finset V) (G H : SimpleGraph V) :
    revealed A G=revealed A H ↔ (∀a∈A,∀b∈A,G.Adj a b ↔ H.Adj a b) ∧
      (∀ a∈A,(neighborCount G univ a:Bit)=(neighborCount H univ a:Bit)) ∧
      (G.edgeFinset.card:Bit)=(H.edgeFinset.card:Bit) := by
  simp only [revealed,Prod.mk.injEq]
  apply and_congr
  · constructor
    · intro eq a ha b hb
      exact (congrFun (congrFun (SimpleGraph.ext_iff.mp eq) ⟨a,ha⟩) ⟨b,hb⟩).to_iff
    · intro agree
      ext a b
      exact agree _ a.prop _ b.prop
  · apply and_congr_left
    intro _
    exact ⟨fun h a ha=>congrFun h ⟨a,ha⟩,fun h=>funext fun a=>h _ a.prop⟩

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_revelation_iff (e : V≃W) (A : Finset V) (G H : SimpleGraph V) :
    revealed (A.map e.toEmbedding) (e.simpleGraph G)=revealed (A.map e.toEmbedding) (e.simpleGraph H) ↔
      revealed A G=revealed A H := by
  rw [revealed_iff,revealed_iff]
  have degree (X : SimpleGraph V) (a : V) :
      neighborCount (e.simpleGraph X) univ (e a)=neighborCount X univ a := by
    rw [←map_univ_equiv e,relabel_neighborCount]
  have size (X : SimpleGraph V) : (e.simpleGraph X).edgeFinset.card=X.edgeFinset.card := by
    let iso : X ≃g e.simpleGraph X := ⟨e,by simp⟩
    exact (@Iso.card_edgeFinset_eq _ _ _ _ iso _ (@SimpleGraph.fintypeEdgeSet _ _ _ (fun _ _=>Classical.propDecidable _))).symm
  simp only [forall_mem_map,Equiv.toEmbedding_apply,degree,size]
  simp only [Equiv.simpleGraph_apply,comap_adj,Equiv.symm_apply_apply]

theorem failureAt_relabel (e : V≃W) {p : ℝ} (hp : 0<p) (hq : p<1) (A : Finset V) (G : SimpleGraph V) :
    failureAt p hp.le hq.le (A.map e.toEmbedding) (e.simpleGraph G)=failureAt p hp.le hq.le A G := by
  let P := graphLaw V p hp.le hq.le
  let Q := graphLaw W p hp.le hq.le
  have gpos := graphLaw_positive hp hq G
  have hpos := graphLaw_positive hp hq (e.simpleGraph G)
  rw [failureAt_eq _ _ _ _ (hpos.trans_le (mass_le_prob _ _ rfl)),
      failureAt_eq _ _ _ _ (gpos.trans_le (mass_le_prob _ _ rfl))]
  unfold partiallyRevealed
  rw [prob_condition,prob_condition]
  have transfer (E : SimpleGraph W→Prop) : prob Q E=prob P (fun X=>E (e.simpleGraph X)) := by
    change prob (graphLaw W p hp.le hq.le) E=_
    rw [←relabel_graphLaw e p hp.le hq.le,prob_after_push]
  change prob Q _ / prob Q _ = prob P _ / prob P _
  rw [transfer,transfer]
  simp only [relabel_evenDegenerate,relabel_revelation_iff]

theorem failureAt_le_card {p α : ℝ} (hp : 0<p) (hq : p<1) (A : Finset V)
    (admissible : (A.card:ℝ)≤(Fintype.card V:ℝ)^(1-2*α)) (G : SimpleGraph V) :
    failureAt p hp.le hq.le A G≤failure α p hp.le hq.le (Fintype.card V) := by
  let e := Fintype.equivFin V
  rw [←failureAt_relabel e hp hq A G]
  exact failureAt_le _ _ _ (by simpa using admissible) _

theorem partiallyRevealed_failure_le {p α : ℝ} (hp : 0<p) (hq : p<1) (A : Finset V)
    (admissible : (A.card:ℝ)≤(Fintype.card V:ℝ)^(1-2*α)) (G : SimpleGraph V)
    (live : 0<prob (graphLaw V p hp.le hq.le) (fun H=>revealed A H=revealed A G)) :
    prob (partiallyRevealed p hp.le hq.le A (revealed A G) live) (fun H=>¬EvenDegenerate H)≤
      failure α p hp.le hq.le (Fintype.card V) := by
  rw [←failureAt_eq _ _ _ _ live]
  exact failureAt_le_card hp hq A admissible G

end
end EvenDegeneracy.Random
