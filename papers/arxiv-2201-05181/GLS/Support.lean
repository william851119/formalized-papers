import GLS.Fibers
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The induced supports occurring in the proof of estimate (4). -/

namespace GLS
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem phi_support_iff (H : Finset V) {t : ℕ} (ht : 3≤t) (hH : H.card=t+1) :
    (phiCenters G H).Nonempty ↔ (G.induce (H:Set V)).Connected ∧
      ∃ S ⊆ H, G.IsNClique t S := by
  classical
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨hu, cl, v, hv, adj⟩ := Finset.mem_filter.mp h
    have hv' := Finset.mem_of_mem_erase hv
    constructor
    · apply (G.induce (H:Set V)).connected_iff_exists_forall_reachable.mpr
      refine ⟨⟨v,hv'⟩, fun x ↦ ?_⟩
      by_cases eq : v=x.val
      · have ex : (⟨v,hv'⟩ : ↥(H:Set V))=x := Subtype.ext eq
        rw [ex]
      · apply SimpleGraph.Adj.reachable
        change G.Adj v x.val
        by_cases xu : x.val=u
        · simpa [xu] using adj.symm
        · exact cl hv (Finset.mem_erase.mpr ⟨xu,x.property⟩) eq
    · exact ⟨H.erase u, Finset.erase_subset .., cl, by rw [Finset.card_erase_of_mem hu,hH]; omega⟩
  · rintro ⟨conn,S,sub,cs⟩
    have ds : (H \ S).card = 1 := by rw [Finset.card_sdiff_of_subset sub,cs.card_eq,hH]; omega
    obtain ⟨u,du⟩ := Finset.card_eq_one.mp ds
    have hD : u ∈ H \ S := by simp [du]
    obtain ⟨hu,us⟩ := Finset.mem_sdiff.mp hD
    have rest : H.erase u=S := by
      ext x
      constructor
      · intro hx
        by_contra hn
        have hd : x∈H \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx,hn⟩
        exact Finset.ne_of_mem_erase hx (by simpa [du] using hd)
      · intro hx
        exact Finset.mem_erase.mpr ⟨fun eq ↦ us (eq ▸ hx),sub hx⟩
    haveI : Nontrivial ↥(H:Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa [hH] using (by omega : 1<t+1))
    obtain ⟨w,hw⟩ := conn.preconnected.exists_adj_of_nontrivial (⟨u,hu⟩ : ↥(H:Set V))
    have ha : G.Adj u w.val := hw
    refine ⟨u, Finset.mem_filter.mpr ⟨hu, rest ▸ cs.isClique, w.val,?_,ha⟩⟩
    exact Finset.mem_erase.mpr ⟨ha.ne.symm,w.property⟩

theorem omega_support_iff (H : Finset V) {t : ℕ} (ht : 3≤t) (hH : H.card=t+1) :
    (omegaCenters G H).Nonempty ↔ (G.induce (H:Set V)).Connected ∧
      ∃ S ⊆ H, G.IsNClique t S := by
  classical
  rw [← phi_support_iff G H ht hH]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨hw,adj,u,hu,cl⟩ := Finset.mem_filter.mp h
    obtain ⟨uw,uh⟩ := Finset.mem_erase.mp hu
    have wh : w ∈ H.erase u := Finset.mem_erase.mpr ⟨uw.symm,hw⟩
    have de : (H.erase w).erase u = (H.erase u).erase w := by ext x; simp [and_left_comm]
    rw [de] at cl
    have full : G.IsClique (H.erase u : Finset V) := by
      intro a ha b hb ab
      by_cases aw : a=w
      · subst a
        exact adj b (Finset.mem_erase.mpr ⟨ab.symm,Finset.mem_of_mem_erase hb⟩)
      by_cases bw : b=w
      · subst b
        exact (adj a (Finset.mem_erase.mpr ⟨aw,Finset.mem_of_mem_erase ha⟩)).symm
      exact cl (Finset.mem_erase.mpr ⟨aw,ha⟩) (Finset.mem_erase.mpr ⟨bw,hb⟩) ab
    exact ⟨u,Finset.mem_filter.mpr ⟨uh,full,w,wh,(adj u hu).symm⟩⟩
  · exact fun hp ↦ Finset.card_pos.mp ((Finset.card_pos.mpr hp).trans_le (centers_le G ht H hH))

end GLS
