import VertexMinor.BipartiteFairLaw
import VertexMinor.AlignPivot
import VertexMinor.PivotTransfer

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {r : ℕ} {I J : Type*}

/-- Every aligned target reached by the matrix process is an ordered pivot-minor
on its prescribed original vertices. -/
theorem aligned_minor {H : Host I J r} (good : Aligned H) (C : Matrix I J Bit) :
    (ofMatrix (Matrix.of (Function.curry H))).MinorOn
      (Align.crossMap Function.Embedding.inl Function.Embedding.inl) (ofMatrix C) := by
  classical
  let A := Matrix.of (Function.curry H)
  obtain ⟨L,legal,entries⟩ := good (Function.uncurry C)
  have init : Tracks (ofMatrix A) Function.Embedding.inl Function.Embedding.inr A Set.univ Set.univ :=
    ⟨fun i _=>⟨i,rfl⟩,fun j _=>by simp [ofMatrix],fun i _ j _=>Align.cross_bit A i j⟩
  obtain ⟨G,piv,tracked⟩ := legal.realize init (fun _ _=>⟨Set.mem_univ _,Set.mem_univ _⟩)
  letI : DecidableEq (I⊕Fin r) := Classical.decEq _
  letI : DecidableEq (J⊕Fin r) := Classical.decEq _
  have left (i : I) : Sum.inl i ∈ (Set.univ\((fullPairs (I:=I) (J:=J) L).map Prod.fst).toFinset : Set (I⊕Fin r)) := by
    simp [fullPairs,List.map_map,Function.comp_def]
  have right (j : J) : Sum.inl j ∈ (Set.univ\((fullPairs (I:=I) (J:=J) L).map Prod.snd).toFinset : Set (J⊕Fin r)) := by
    simp [fullPairs,List.map_map,Function.comp_def]
  let keep := Align.crossMap (Function.Embedding.inl : I ↪ I⊕Fin r) (Function.Embedding.inl : J ↪ J⊕Fin r)
  refine ⟨G,piv,Align.ordered_matrix (G.restrict keep) C ?_ ?_⟩
  · ext z
    cases z with
    | inl i =>
      change Sum.inl (Sum.inl i)∈G.left ↔ Sum.inl i∈Set.range Sum.inl
      simpa using tracked.left _ (left i)
    | inr j =>
      change Sum.inr (Sum.inl j)∈G.left ↔ Sum.inr j∈Set.range Sum.inl
      simpa using tracked.right _ (right j)
  · intro i j
    change G.graph.Adj (.inl (.inl i)) (.inr (.inl j)) ↔ C i j=1
    have bit := (tracked.entry _ (left i) _ (right j)).trans (entries i j)
    change Kernel.of_adj G.graph (.inl (.inl i)) (.inr (.inl j))=C i j at bit
    rw [←bit]
    simp [Kernel.of_adj]

theorem fair_minor_failure [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    prob (Align.flatLaw (Matrix (I⊕Fin r) (J⊕Fin r) Bit)) (fun A=>
      ¬∀ C : Matrix I J Bit,(ofMatrix A).MinorOn
        (Align.crossMap Function.Embedding.inl Function.Embedding.inl) (ofMatrix C)) ≤
    (2:ℝ)^(2*(Fintype.card I*Fintype.card J))*(7/8:ℝ)^r := by
  let e : Host I J r ≃ Matrix (I⊕Fin r) (J⊕Fin r) Bit := Equiv.curry _ _ Bit
  rw [←Align.flat_prob_equiv e,Align.flat_iid]
  refine le_trans (prob_mono _ _ (fun H=>¬Aligned H) ?_) fair_aligned
  exact fun H miss good=>miss (aligned_minor good)

end
end VertexMinor.Bipartite
