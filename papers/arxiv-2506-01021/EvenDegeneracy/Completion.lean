import EvenDegeneracy.CompletionRemoval
import EvenDegeneracy.Random.Failure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace EvenDegeneracy.Completion
open Finset SimpleGraph Random Vertex Filter
open scoped Classical Topology
noncomputable section

private abbrev Outside (I E : Type) := I ⊕ I ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ E

private def split {I E : Type} : Vertex I E ≃ I ⊕ Outside I E where
  toFun
    | a i => .inl i
    | x i => .inr (.inl i)
    | y i => .inr (.inr (.inl i))
    | w => .inr (.inr (.inr (.inl ())))
    | t₁ => .inr (.inr (.inr (.inr (.inl ()))))
    | t₂ => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | b => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | extra e => .inr (.inr (.inr (.inr (.inr (.inr (.inr e))))))
  invFun := Sum.elim a (Sum.elim x (Sum.elim y (Sum.elim (fun _ => w)
    (Sum.elim (fun _ => t₁) (Sum.elim (fun _ => t₂) (Sum.elim (fun _ => b) extra))))))
  left_inv v := by cases v <;> rfl
  right_inv z := by rcases z with i|i|i|⟨⟩|⟨⟩|⟨⟩|⟨⟩|e <;> rfl

private theorem relabel {n : ℕ} (A : Finset (Fin n)) (room : 3*A.card+4≤n) :
    ∃ e : Vertex A (Fin (n-(3*A.card+4))) ≃ Fin n, ∀ i, e (a i) = i.val := by
  let E := Fin (n-(3*A.card+4))
  have count : Fintype.card (Outside A E) = Fintype.card {v : Fin n // v∉A} := by
    rw [Fintype.card_subtype_compl]
    simp [Outside,E]
    omega
  let outer := Fintype.equivOfCardEq count
  exact ⟨split.trans ((Equiv.sumCongr (Equiv.refl _) outer).trans (Equiv.sumCompl (·∈A))),fun _ => rfl⟩

private theorem neighborCount_map {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    neighborCount (G.map e.toEmbedding) (S.map e.toEmbedding) (e v) = neighborCount G S v := by
  unfold neighborCount
  rw [← card_map (f:=e.toEmbedding) (s:=S.filter (G.Adj v))]
  congr 1
  ext u
  obtain ⟨w,rfl⟩ := e.surjective u
  simp
  intro _
  exact map_adj_apply (f:=e.toEmbedding)

private theorem elim_map {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    {G : SimpleGraph V} {S T : Finset V} (h : Eliminates G S T) :
    Eliminates (G.map e.toEmbedding) (S.map e.toEmbedding) (T.map e.toEmbedding) := by
  induction h with
  | refl => exact .refl _
  | step v mem legal _ ih =>
    apply Eliminates.step (e v) (mem_map.mpr ⟨v,mem,rfl⟩)
    · rwa [neighborCount_map]
    · simpa only [map_erase,Equiv.toEmbedding_apply] using ih

/-- Every prescription of the revealed graph, its full degree parities, and
the total edge parity admits an even-degenerate completion when 3|A|+4≤n. -/
theorem prescribed {n : ℕ} (A : Finset (Fin n)) (room : 3*A.card+4≤n)
    (H : SimpleGraph A) (π : A → Bit) (s : Bit) :
    ∃ G : SimpleGraph (Fin n), revealed A G = (H,π,s) ∧ EvenDegenerate G := by
  obtain ⟨e,base⟩ := relabel A room
  let E := Fin (n-(3*A.card+4))
  obtain ⟨t,par⟩ := set_edge_parity (E:=E) H π s
  let G : SimpleGraph (Vertex A E) := graph H π t
  refine ⟨G.map e.toEmbedding,?_,?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (G.map e.toEmbedding).induce (A : Set (Fin n)) = H
      ext i j
      change (G.map e.toEmbedding).Adj i.val j.val ↔ H.Adj i j
      rw [←base i,←base j]
      exact map_adj_apply
    · funext i
      change (neighborCount (G.map e.toEmbedding) univ i.val : Bit) = π i
      rw [←base i,←map_univ_equiv e,neighborCount_map]
      exact degree_base H π t i
    · simp only [revealed]
      apply Eq.trans _ par
      congr 1
      symm
      exact @Iso.card_edgeFinset_eq _ _ _ _ (Iso.map e G) _
        (@SimpleGraph.fintypeEdgeSet _ _ _ (fun _ _ => Classical.propDecidable _))
  · obtain ⟨T,small,elim⟩ := graph_evenDegenerate (E:=E) H π t
    refine ⟨T.map e.toEmbedding,by simpa using small,?_⟩
    simpa only [map_univ_equiv] using elim_map e elim

/-- Lemma 6.1. For all sufficiently large n every admissible revelation
has a positive-probability even-degenerate completion. -/
theorem lemma6_1 {p α : ℝ} (hp : 0<p) (hq : p<1) (ha : 0<α) (_ha' : α<1/2) :
    ∀ᶠ n in atTop, failure α p hp.le hq.le n < 1 := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(-(2*α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0<2*α)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1/6),eventually_ge_atTop (8:ℕ)]
    with n small hn
  apply failure_lt_of_completion α hp hq n
  intro A size G
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have eq : (n:ℝ)^(1-2*α) = (n:ℝ)*(n:ℝ)^(-(2*α)) := by
    rw [sub_eq_add_neg,Real.rpow_add np,Real.rpow_one]
  rw [eq] at size
  have bound := mul_le_mul_of_nonneg_left small.le np.le
  have eight : (8:ℝ)≤n := by exact_mod_cast hn
  have room : 3*A.card+4≤n := by exact_mod_cast (show 3*(A.card:ℝ)+4≤n by linarith)
  let info := revealed A G
  exact prescribed A room info.1 info.2.1 info.2.2

end
end EvenDegeneracy.Completion
