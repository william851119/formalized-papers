import HypergraphJoints.ConeCount
import HypergraphJoints.ConePadding

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section

/-- The unprojected Friedgut–Kahn statement also permits a pattern on no
vertices. There is at most one embedding, and an appropriate host realizes
one once the budget allows all the edges of the empty-ground pattern. -/
theorem zero_copy_estimates (H : Finset (Finset (Fin 0))) :
    rho H=0 ∧
    (∀(V : Type) [Fintype V] (G : Finset (Finset V)),(embeddings H G).card≤1) ∧
    ∀n≥H.card,∃(V : Type) (inst : Fintype V) (G : Finset (Finset V)),
      G.card=n ∧ 1≤(@supports 0 V inst H 0 G).card := by
  have noiso : NoIsolates H := fun v=>v.elim0
  obtain ⟨_,⟨x,_,opt⟩⟩:=optimal_weights H noiso
  refine ⟨by simpa using opt.symm,?_,?_⟩
  · intro V _ G
    exact card_le_one.mpr (fun _ _ _ _=>Subsingleton.elim _ _)
  · intro n hn
    have member : (∅ : Finset (Fin 0))∈supports H 0 H := by
      apply mem_supports.mpr
      apply zero_contains.mpr
      exact ⟨Function.Embedding.refl _,by simp,by simp⟩
    obtain ⟨G,size,le⟩:=pad_host H 0 n H hn
    exact ⟨_,inferInstance,G,size,(card_pos.mpr ⟨∅,member⟩).trans_le le⟩

theorem all_copy_estimates (simple : SimpleBound) {d : ℕ} {H : Finset (Finset (Fin d))}
    (noiso : NoIsolates H) :
    ∃c C:ℝ, 0<c ∧ 0<C ∧
      (∀(V : Type) [Fintype V] (G : Finset (Finset V)),
        ((embeddings H G).card:ℝ)≤C*(G.card:ℝ)^(rho H)) ∧
      ∀n≥H.card, ∃(V : Type) (inst : Fintype V) (G : Finset (Finset V)),
        G.card=n ∧ c*(n:ℝ)^(rho H)≤(@supports d V inst H 0 G).card := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · obtain ⟨opt,upper,lower⟩:=zero_copy_estimates H
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_,?_⟩
    · intro V _ G
      simpa [opt] using (Nat.cast_le.mpr (upper V G) : ((embeddings H G).card:ℝ)≤(1:ℕ))
    · intro n hn
      obtain ⟨V,inst,G,size,count⟩:=lower n hn
      exact ⟨V,inst,G,size,by simpa [opt] using (Nat.cast_le.mpr count : ((1:ℕ):ℝ)≤_)⟩
  · exact copy_estimates simple noiso hd

end
end HypergraphJoints.Cone
