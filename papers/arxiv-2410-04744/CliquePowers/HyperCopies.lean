import CliquePowers.CompleteCopies

namespace CliquePowers

open Finset
noncomputable section

/-- The r-faces of graph cliques detect all edges of a t-set when 2 ≤ r ≤ t. -/
theorem hyperCliques_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr : 2≤r) (ht : r≤t) :
    hyperCliques (G.cliqueFinset r) r t = G.cliqueFinset t := by
  ext s
  simp only [hyperCliques,mem_filter,mem_powersetCard_univ,SimpleGraph.mem_cliqueFinset_iff]
  constructor
  · rintro ⟨hs,hsub⟩
    refine ⟨?_,hs⟩
    intro v hv w hw hne
    have pair : ({v,w}:Finset V) ⊆ s := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> assumption
    obtain ⟨a,ha,has,hcard⟩ := exists_subsuperset_card_eq pair (by simpa [hne] using hr)
      (hs ▸ ht)
    have hc := SimpleGraph.mem_cliqueFinset_iff.mp (hsub (mem_powersetCard.mpr ⟨has,hcard⟩))
    exact hc.isClique (ha (by simp)) (ha (by simp)) hne
  · intro h
    refine ⟨h.card_eq,?_⟩
    intro a ha
    obtain ⟨has,hcard⟩ := mem_powersetCard.mp ha
    exact SimpleGraph.mem_cliqueFinset_iff.mpr ⟨h.isClique.subset has,hcard⟩

def hyperCopies (q u r : ℕ) := (completeCopies q u).cliqueFinset r

theorem hyperCopies_uniform (q u r : ℕ) : Uniform (hyperCopies q u r) r :=
  fun _ he => (SimpleGraph.mem_cliqueFinset_iff.mp he).card_eq

theorem hyperCopies_cliqueCount (q u : ℕ) {r t : ℕ} (hr : 2≤r) (ht : r≤t) :
    (hyperCliques (hyperCopies q u r) r t).card = q*u.choose t := by
  rw [hyperCopies,hyperCliques_cliqueFinset _ hr ht]
  exact completeCopies_cliqueCount q u t (by omega)

theorem hyperCopies_codegree {q u r j : ℕ} (hj : 0<j) (hr : j≤r)
    {s : Finset (Fin q × Fin u)} (hs : s.card=j) :
    codegree (hyperCopies q u r) s =
      if s ∈ (completeCopies q u).cliqueFinset j then (u-j).choose (r-j) else 0 := by
  let G := completeCopies q u
  by_cases hc : s∈G.cliqueFinset j
  · obtain ⟨v,hv⟩ := card_pos.mp (hs ▸ hj)
    have hsub : s ⊆ part u v.1 := by
      intro w hw
      by_cases he : v=w
      · exact mem_part.mpr (congrArg Prod.fst he)
      exact mem_part.mpr ((SimpleGraph.mem_cliqueFinset_iff.mp hc).isClique hv hw he).1
    have he : ((hyperCopies q u r).filter (s ⊆ ·)) =
        ((part u v.1).powersetCard r).filter (s ⊆ ·) := by
      ext a
      rw [mem_filter,mem_filter,hyperCopies,completeCopies_cliqueFinset q u r (by omega)]
      constructor
      · rintro ⟨ha,hsa⟩
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
        have eq := mem_part.mp ((mem_powersetCard.mp hi).1 (hsa hv))
        exact ⟨eq ▸ hi,hsa⟩
      · rintro ⟨ha,hsa⟩
        exact ⟨mem_biUnion.mpr ⟨v.1,mem_univ _,ha⟩,hsa⟩
    rw [if_pos hc,codegree,he,card_filter_powersetCard_subset _ _ _ hsub (hs ▸ hr),card_part,hs]
  · rw [if_neg hc,codegree,card_eq_zero,filter_eq_empty_iff]
    intro a ha hsa
    have h := SimpleGraph.mem_cliqueFinset_iff.mp ha
    exact hc (SimpleGraph.mem_cliqueFinset_iff.mpr ⟨h.isClique.subset hsa,hs⟩)

/-- In q disjoint complete uniform hypergraphs only j-sets lying in one copy contribute. -/
theorem hyperCopies_power (q u : ℕ) {r j : ℕ} {p : ℝ} (hj : 0<j) (hr : j≤r) (hp : 0<p) :
    hyperPower (hyperCopies q u r) j p =
      (q:ℝ)*(u.choose j : ℝ)*((u-j).choose (r-j) : ℝ)^p := by
  let C := (completeCopies q u).cliqueFinset j
  let S := (univ : Finset (Fin q × Fin u)).powersetCard j
  have subset : C ⊆ S := fun s hs => mem_powersetCard_univ.mpr
    (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
  change ∑ s ∈ S, _ = _
  rw [← sum_subset subset (f:=fun s => (codegree (hyperCopies q u r) s:ℝ)^p) (by
    intro s hs hn
    rw [hyperCopies_codegree hj hr (mem_powersetCard_univ.mp hs),if_neg hn,Nat.cast_zero,
      Real.zero_rpow hp.ne'])]
  calc
    _ = ∑ _s ∈ C, ((u-j).choose (r-j) : ℝ)^p := by
      apply sum_congr rfl
      intro s hs
      rw [hyperCopies_codegree hj hr ((SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq),if_pos hs]
    _ = _ := by
      have hcard : C.card=q*u.choose j := completeCopies_cliqueCount q u j hj
      simp [hcard]

end
end CliquePowers
