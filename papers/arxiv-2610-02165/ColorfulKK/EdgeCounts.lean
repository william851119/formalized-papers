import ColorfulKK.Triangle

namespace ColorfulKK.Graph
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d : ℕ} (G : Graph V r)

omit [Fintype V] [DecidableEq V] in
theorem proper_mono {S T : Finset V} (sub : S⊆T) (h : G.Proper T) : G.Proper S :=
  ⟨fun u hu v hv ne=>h.1 u (sub hu) v (sub hv) ne,
    fun u hu v hv w hw ij ik jk=>h.2 u (sub hu) v (sub hv) w (sub hw) ij ik jk⟩

def directed (G : Graph V r) := (G.cliques 2).biUnion offDiag

theorem card_directed : (G.directed).card≤2*(G.cliques 2).card := by
  refine (card_biUnion_le (s:=G.cliques 2) (t:=offDiag)).trans ?_
  have sz (S : Finset V) (h : S∈G.cliques 2) : S.offDiag.card=2 := by
    rw [offDiag_card,(G.mem_cliques.mp h).1]
  calc
    _ ≤ ∑_∈G.cliques 2,2 := (sum_congr rfl sz).le
    _ = 2*(G.cliques 2).card := by simp [Nat.mul_comm]

theorem sample_pair_edge (i j : Fin d) (ne : i≠j) (a : G.Sample d) :
    {G.vertex i a,G.vertex j a}∈G.cliques 2 := by
  apply G.mem_cliques.mpr
  exact ⟨card_pair (G.vertices_ne a ne),G.proper_mono (insert_subset (a.2 i).prop (singleton_subset_iff.mpr (a.2 j).prop))
    (G.mem_cliques.mp a.1.prop).2⟩

theorem pair_mem_directed (i j : Fin d) (ne : i≠j) (a : G.Sample d) : G.pair i j a∈G.directed :=
  mem_biUnion.mpr ⟨_,G.sample_pair_edge i j ne a,mem_offDiag.mpr
    ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _),G.vertices_ne a ne⟩⟩

theorem pair_entropy_bound (P : Law (G.Sample d)) (i j : Fin d) (ne : i≠j) :
    nats (push P (G.pair i j))≤log (2*(G.cliques 2).card : ℝ) := by
  let L := push P (G.pair i j)
  have sub : support L⊆G.directed := by
    intro z hz
    obtain ⟨a,rfl,_⟩ := (push_mass_pos_iff ..).mp ((mem_support L _).mp hz)
    exact G.pair_mem_directed i j ne a
  have le := (card_le_card sub).trans G.card_directed
  exact (support_bound L).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty L)))
    (by exact_mod_cast le))

end
end ColorfulKK.Graph
