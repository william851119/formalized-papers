import HypergraphJoints.ConeFacets
import KKEntropy.PartialMain
import CliquePowers.Parameter

namespace HypergraphJoints.Cone
open Finset CliquePowers KKEntropy KKEntropy.Questions
open scoped Classical
noncomputable section
variable {d : ℕ} {V : Type} [Fintype V]

theorem partial_shadow_count (hd : 2≤d) (t : ℕ) (G : Finset (Finset V))
    {x : ℝ} (hx : (d:ℝ)≤x) (budget : (G.card:ℝ)≤realChoose x (d-1)) :
    ((supports (facets d) t G).card:ℝ)≤realChoose x d := by
  let A := supports (facets d) t G
  by_cases live : A.Nonempty
  · obtain ⟨y,hy,top⟩:=link_interpolation (k:=d) (h:=d) (N:=A.card)
      (by omega) le_rfl (by simpa using card_pos.mpr live)
    have sh := theorem5_4_positive (k:=t) (r:=d+t) (by omega) A (facetEdges d t G)
      (fun D h=>support_card h) (fun E h=>(mem_filter.mp h).2)
      (by simpa only [Nat.add_sub_cancel] using facets_partialShadow (d:=d) (t:=t) G)
      live y (by simpa only [Nat.add_sub_cancel] using hy)
      (by simpa only [Nat.add_sub_cancel] using top.symm)
    rw [Nat.add_sub_cancel] at sh
    have le := sh.trans ((Nat.cast_le.mpr (card_filter_le ..)).trans budget)
    have left : ((d-1:ℕ):ℝ)-1<x := by rw [Nat.cast_sub (by omega : 1≤d)]; push_cast; linarith
    have right : ((d-1:ℕ):ℝ)-1<y := by rw [Nat.cast_sub (by omega : 1≤d)]; push_cast; linarith
    have yx : y≤x := by
      by_contra! lt
      exact ((realChoose_strictMono (d-1) (by omega) left right lt).not_ge le)
    change (A.card:ℝ)≤_
    rw [←top]
    exact (realChoose_strictMono d (by omega)).monotoneOn
      (show (d:ℝ)-1<y by linarith) (show (d:ℝ)-1<x by linarith) yx
  · change (A.card:ℝ)≤_
    rw [not_nonempty_iff_eq_empty.mp live,card_empty,Nat.cast_zero]
    exact (realChoose_positive (show (d:ℝ)-1<x by linarith)).le

/-- Theorem 1.4. Lovász's numerical bound is unchanged for all cones of
the complete codimension-one hypergraph. -/
theorem theorem1_4 (hd : 2≤d) (t n : ℕ) {x : ℝ} (hx : (d:ℝ)≤x)
    (size : (n:ℝ)=realChoose x (d-1)) :
    (maximum (facets d) t n:ℝ)≤realChoose x d := by
  obtain ⟨V,inst,G,budget,points⟩:=(maximum_spec (facets_noIsolates hd) (by omega) t n).1
  letI := inst
  rw [←points]
  exact partial_shadow_count hd t G hx (by rw [budget,size])

/-- Theorem 1.1, counting d-cliques in a (d-1)-uniform hypergraph. -/
theorem theorem1_1 (hd : 2≤d) (G : Finset (Finset V))
    (_uniform : ∀E∈G,E.card=d-1) {x : ℝ} (hx : (d:ℝ)≤x)
    (size : (G.card:ℝ)=realChoose x (d-1)) :
    ((supports (facets d) 0 G).card:ℝ)≤realChoose x d :=
  partial_shadow_count hd 0 G hx size.le

end
end HypergraphJoints.Cone
