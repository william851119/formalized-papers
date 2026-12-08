import GraphPolyNormal.GraphApplications
import GraphPolyNormal.SplitDensity
import GraphPolyNormal.CompleteLimit

namespace GraphPolyNormal.Graphs
open Filter Asymptotics SimpleGraph
open scoped Topology Classical
noncomputable section

theorem connected_edge_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (conn : G.Connected) :
    Fintype.card V-1≤G.edgeFinset.card ∧ G.edgeFinset.card≤(Fintype.card V).choose 2 := by
  have low := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card] at low
  exact ⟨by omega,G.card_edgeFinset_le_card_choose_two⟩

theorem remark4_2_i {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)]
    (G : (n:ℕ)→SimpleGraph (V n)) [∀n,DecidableRel (G n).Adj] (conn : ∀n,(G n).Connected)
    (live : ∀ᶠ n in atTop,2≤order (G n))
    (sparse : Tendsto (fun n=>((G n).edgeFinset.card:ℝ)/(order (G n):ℝ)^2) atTop (𝓝 0)) :
    Normal (fun n=>unsignedRow ((G n).lapMatrix ℝ).charpoly) := by
  apply corollary4_1 G conn live
  apply isLittleO_of_tendsto' _ sparse
  filter_upwards [live] with n hn
  have pos : 0<(order (G n):ℝ) := by exact_mod_cast (show 0<order (G n) by omega)
  exact fun z=>False.elim ((pow_pos pos 2).ne' z)

end
end GraphPolyNormal.Graphs
