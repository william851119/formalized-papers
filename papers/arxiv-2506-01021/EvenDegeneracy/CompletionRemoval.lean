import EvenDegeneracy.CompletionGraph

namespace EvenDegeneracy.Completion
open Finset SimpleGraph Random Vertex
open scoped Classical
noncomputable section

private theorem remove_even {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {v : V} (mem : v∈S) (par : Even (neighborCount G S v))
    (next : EvenDegenerateOn G (S.erase v)) : EvenDegenerateOn G S := by
  obtain ⟨T,hT,rest⟩ := next
  exact ⟨T,hT,.step v mem par rest⟩

private theorem after_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u v : V} (mem : u∈S) (adj : G.Adj v u)
    (odd : ¬Even (neighborCount G S v)) : Even (neighborCount G (S.erase u) v) := by
  have sum := card_erase_add_one (mem_filter.mpr ⟨mem,adj⟩)
  rw [neighborCount,filter_erase]
  rw [Nat.even_iff] at odd ⊢
  unfold neighborCount at odd
  omega

/-- Once all edges are supported on at most two vertices, remove the isolates. -/
private theorem edge_remnant {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (K : Finset V) (small : K.card≤2) (S : Finset V)
    (support : ∀ v∈S, ∀ u∈S, G.Adj v u → v∈K) : EvenDegenerateOn G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sub : S ⊆ K
    · exact ⟨S,(card_le_card sub).trans small,.refl _⟩
    obtain ⟨v,hv,abs⟩ := not_subset.mp sub
    have iso : S.filter (G.Adj v) = ∅ := filter_eq_empty_iff.mpr
      (fun u hu adj => abs (support v hv u hu adj))
    apply remove_even hv (by simp [neighborCount,iso])
    exact ih _ (erase_ssubset hv) fun a ha b hb => support a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)

variable {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
variable (H : SimpleGraph I) (π : I → Bit) (t : Bool)

private theorem remove_center (S : Finset (Vertex I E))
    (hw : w∈S) (h₁ : t₁∈S) (h₂ : t₂∈S) (empty : ∀ i, a i∉S) :
    EvenDegenerateOn (graph H π t) S := by
  let G : SimpleGraph (Vertex I E) := graph H π t
  change EvenDegenerateOn G S
  have rem (R : Finset (Vertex I E)) (sub : R⊆S) (noW : w∉R) : EvenDegenerateOn G R := by
    apply edge_remnant G ({t₁,t₂} : Finset (Vertex I E)) (by simp) R
    intro v hv u hu adj
    have ha := fun i => (fun h => empty i (sub h) : a i∈R → False)
    cases v <;> cases u <;> simp_all [G,graph,adjacent]
  by_cases even : Even (neighborCount G S w)
  · exact remove_even hw even (rem _ (erase_subset ..) (by simp))
  have pair : S.filter (G.Adj t₁) = {w,t₂} := by
    ext v
    cases v <;> simp [G,graph,adjacent,hw,h₂]
  have legal : Even (neighborCount G S t₁) := by simp [neighborCount,pair]
  have next := after_neighbor h₁ (show G.Adj w t₁ from trivial) even
  apply remove_even h₁ legal
  apply remove_even (v:=w) (by simp [hw]) next
  exact rem _ ((erase_subset ..).trans (erase_subset ..)) (by simp)

private theorem remove_bases (S : Finset (Vertex I E)) (hw : w∈S) (h₁ : t₁∈S) (h₂ : t₂∈S)
    (privateX : ∀ i, a i∈S → x i∈S) : EvenDegenerateOn (graph H π t) S := by
  let G : SimpleGraph (Vertex I E) := graph H π t
  change EvenDegenerateOn G S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : ∃ i, a i∈S
    · obtain ⟨i,hi⟩ := ne
      by_cases par : Even (neighborCount G S (a i))
      · apply remove_even hi par
        apply ih _ (erase_ssubset hi) (by simp [hw]) (by simp [h₁]) (by simp [h₂])
        intro j hj
        simp [privateX j (mem_of_mem_erase hj)]
      · have hx := privateX i hi
        have pair : S.filter (G.Adj (x i)) = {a i,w} := by
          ext v
          cases v <;> simp [G,graph,adjacent,hw,eq_comm]
          aesop
        have legal : Even (neighborCount G S (x i)) := by simp [neighborCount,pair]
        have next := after_neighbor hx (show G.Adj (a i) (x i) from rfl) par
        apply remove_even hx legal
        apply remove_even (v:=a i) (by simp [hi]) next
        apply ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hx))
          (by simp [hw]) (by simp [h₁]) (by simp [h₂])
        intro j hj
        have hj' : a j∈S := mem_of_mem_erase (mem_of_mem_erase hj)
        have diff : j≠i := by intro eq; subst j; exact notMem_erase _ _ hj
        simp [diff,privateX j hj']
    · apply remove_center H π t S hw h₁ h₂
      exact fun i hi => ne ⟨i,hi⟩

/-- Delete each revealed vertex, first removing its private x vertex exactly
when a parity change is needed. Finish at the central triangle. -/
theorem graph_evenDegenerate [Fintype E] :
    EvenDegenerate (graph H π t : SimpleGraph (Vertex I E)) :=
  remove_bases H π t univ (mem_univ _) (mem_univ _) (mem_univ _) (fun _ _ => mem_univ _)

end
end EvenDegeneracy.Completion
