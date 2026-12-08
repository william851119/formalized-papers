import EdgeInducibility.Extrema
import EdgeInducibility.EmbeddingEntropy

namespace EdgeInducibility
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

private def fromSubgraph (S : H.Subgraph) (e : G ≃g S.coe) : G.Copy H :=
  ⟨S.hom.comp e.toHom,Subgraph.hom_injective.comp e.injective⟩

omit [Fintype V] [Fintype W] in
private theorem subgraph_fromIso (S : H.Subgraph) (e : G ≃g S.coe) :
    (fromSubgraph G H S e).toSubgraph=S := by
  simp [fromSubgraph,Copy.toSubgraph,Subgraph.map_comp]

private def fromFiber (S : H.Subgraph) (f : G.Copy H) (hf : f.toSubgraph=S) : G ≃g S.coe :=
  hf ▸ f.isoToSubgraph

omit [Fintype V] [Fintype W] in
private theorem fiber_apply (S : H.Subgraph) (f : G.Copy H) (hf : f.toSubgraph=S) (v : V) :
    (fromFiber G H S f hf v).val=f v := by subst S; rfl

private def ordinaryFiber (S : H.Subgraph) : {f : G.Copy H // f.toSubgraph=S} ≃ (G ≃g S.coe) where
  toFun f := fromFiber G H S f.val f.property
  invFun e := ⟨fromSubgraph G H S e,subgraph_fromIso G H S e⟩
  left_inv f := Subtype.ext (Copy.ext (fun v => fiber_apply G H S f.val f.property v))
  right_inv _ := RelIso.ext (fun v => Subtype.ext (fiber_apply G H S _ _ v))

private def ordinaryTranslate (S : H.Subgraph) (e : G ≃g S.coe) : (G ≃g G) ≃ (G ≃g S.coe) where
  toFun g := g.trans e
  invFun h := h.trans e.symm
  left_inv g := RelIso.ext (fun v => e.symm_apply_apply (g v))
  right_inv h := RelIso.ext (fun v => e.apply_symm_apply (h v))

theorem ordinary_labelled_eq : H.labelledCopyCount G=H.copyCount G*aut G := by
  have fiber (S : H.Subgraph) : Fintype.card {f : G.Copy H // f.toSubgraph=S} =
      if Nonempty (G ≃g S.coe) then aut G else 0 := by
    rw [Fintype.card_congr (ordinaryFiber G H S)]
    by_cases h : Nonempty (G ≃g S.coe)
    · rw [if_pos h]
      exact (Fintype.card_congr (ordinaryTranslate G H S h.some)).symm
    · haveI := not_nonempty_iff.mp h
      simp [h]
  have sum := Fintype.card_congr (Equiv.sigmaFiberEquiv (Copy.toSubgraph : G.Copy H → H.Subgraph)).symm
  rw [Fintype.card_sigma] at sum
  simp only [fiber] at sum
  simpa [labelledCopyCount,copyCount,←sum_filter] using sum

theorem induced_le_ordinary : copies G H≤H.copyCount G := by
  let emb : (G ↪g H) ↪ G.Copy H := ⟨fun f => f.toCopy,fun f g h =>
    RelEmbedding.ext fun v => congrArg (fun p : G.Copy H => p v) h⟩
  have bound : labelled G H≤H.labelledCopyCount G := Fintype.card_le_of_embedding emb
  rw [labelled_eq,ordinary_labelled_eq] at bound
  exact (Nat.mul_le_mul_right_iff (aut_pos G)).mp bound

theorem ordinary_upper (noIsolates : ∀ v,∃ u,G.Adj v u) :
    (H.copyCount G:ℝ)≤(2*(H.edgeFinset.card:ℝ))^(fractionalNumber G)/(aut G:ℝ) := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (aut_pos G))).mpr
  rw [←Nat.cast_mul,←ordinary_labelled_eq]
  rcases Nat.eq_zero_or_pos H.edgeFinset.card with empty|edges
  · cases isEmpty_or_nonempty V with
    | inl h =>
      obtain ⟨x,_,eq⟩ := fractional_attained G
      simp at eq
      simp [←eq]
    | inr h =>
      have free : G.Free H := by
        rintro ⟨f⟩
        obtain ⟨u,adj⟩ := noIsolates (Classical.choice h)
        have edge : s(f (Classical.choice h),f u)∈H.edgeFinset := H.mem_edgeFinset.mpr (f.toHom.map_rel adj)
        rw [card_eq_zero.mp empty] at edge
        exact notMem_empty _ edge
      rw [labelledCopyCount_eq_zero.mpr free,Nat.cast_zero]
      positivity
  · exact embedding_entropy_bound G H noIsolates edges

end
end EdgeInducibility
