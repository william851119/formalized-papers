import EdgeInducibility.FractionalBlowup

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Section 5.1. Enlarging an isolated vertex into any number of isolated
twins creates arbitrarily many induced copies at each fixed feasible budget. -/
theorem unbounded_of_isolated (G : SimpleGraph V) (a : V) (isolated : ∀ v,¬G.Adj a v)
    {m : ℕ} (budget : G.edgeFinset.card≤m) (N : ℕ) :
    ∃ n,∃ H : SimpleGraph (Fin n),H.edgeFinset.card=m ∧ N≤copies G H := by
  let w (v : V) : ℕ := if v=a then N else 1
  let H := blowup G w
  have edges : H.edgeFinset.card=G.edgeFinset.card := by
    rw [show H.edgeFinset.card=∑ e∈G.edgeFinset,edgeWeight w e from blowup_edges G w]
    have one (e : Sym2 V) (he : e∈G.edgeFinset) : edgeWeight w e=1 := by
      induction e using Sym2.inductionOn with
      | _ u v =>
        have adj : G.Adj u v := G.mem_edgeFinset.mp he
        have u_ne : u≠a := fun h => isolated v (h ▸ adj)
        have v_ne : v≠a := fun h => isolated u (h ▸ adj.symm)
        simp [w,u_ne,v_ne]
    simp [sum_congr rfl one]
  have many : N≤copies G H := by simpa [w] using blowup_transversals G w
  let K := H ⊕g matchingHost (m-G.edgeFinset.card)
  have size : K.edgeFinset.card=m := by rw [sum_edges,edges,matchingHost_edges,Nat.add_sub_of_le budget]
  have more := many.trans (copies_mono_host G (SimpleGraph.Embedding.sumInl : H ↪g K))
  exact ⟨_,K.overFin rfl,(K.overFinIso rfl).card_edgeFinset_eq.symm.trans size,more.trans_eq (copies_iso_host G (K.overFinIso rfl))⟩

end
end EdgeInducibility
