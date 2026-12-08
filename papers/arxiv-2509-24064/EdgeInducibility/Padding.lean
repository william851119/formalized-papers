import EdgeInducibility.Extrema
import Mathlib.Combinatorics.SimpleGraph.Sum

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]

private def sumDarts (H : SimpleGraph W) (K : SimpleGraph U) :
    (H ⊕g K).Dart ≃ H.Dart ⊕ K.Dart where
  toFun
    | ⟨(.inl u,.inl v),adj⟩ => .inl ⟨(u,v),adj⟩
    | ⟨(.inr u,.inr v),adj⟩ => .inr ⟨(u,v),adj⟩
  invFun
    | .inl ⟨(u,v),adj⟩ => ⟨(.inl u,.inl v),adj⟩
    | .inr ⟨(u,v),adj⟩ => ⟨(.inr u,.inr v),adj⟩
  left_inv := by rintro ⟨⟨u|u,v|v⟩,adj⟩ <;> first | rfl | simp at adj
  right_inv := by rintro (⟨⟨u,v⟩,adj⟩|⟨⟨u,v⟩,adj⟩) <;> rfl

theorem sum_edges (H : SimpleGraph W) (K : SimpleGraph U) :
    (H ⊕g K).edgeFinset.card=H.edgeFinset.card+K.edgeFinset.card := by
  have eq := Fintype.card_congr (sumDarts H K)
  simp only [Fintype.card_sum,dart_card_eq_twice_card_edges] at eq
  omega

/-- Unused edges can be added in a disjoint matching without losing any copies. -/
theorem copies_le_edgeExtremum_of_le (G : SimpleGraph V) (H : SimpleGraph W)
    (noIsolates : ∀ v,∃ u,G.Adj v u) {m : ℕ} (hm : H.edgeFinset.card≤m) :
    copies G H≤edgeExtremum G m := by
  let K := matchingHost (m-H.edgeFinset.card)
  have bound := (copies_mono_host G (SimpleGraph.Embedding.sumInl : H ↪g H ⊕g K)).trans
    (copies_le_edgeExtremum G _ noIsolates)
  simpa [sum_edges,K,matchingHost_edges,Nat.add_sub_of_le hm] using bound

end
end EdgeInducibility
