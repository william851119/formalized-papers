import GraphPolyNormal.GraphApplications
import GraphPolyNormal.LatticeVariance

namespace GraphPolyNormal.Graphs
open Polynomial SimpleGraph Filter Asymptotics
open scoped Classical
noncomputable section

/-- A constant finite-support row cannot approach a continuous Gaussian. -/
theorem constant_row_not_normal (P : ℝ[X]) : ¬Normal (fun _ : ℕ=>P) := by
  intro normal
  obtain ⟨_,lt⟩ := ((variance_diverges normal).eventually_gt_atTop (variance P)).exists
  exact lt_irrefl _ lt

/-- In Corollary 4.1, singleton connected graphs meet the printed sparsity
test even under its quotient interpretation (the denominator is one). -/
theorem corollary4_1_singleton :
    let G : SimpleGraph Unit := ⊥
    G.Connected ∧ Fintype.card Unit=1 ∧
    ((fun _ : ℕ=>(G.edgeFinset.card:ℝ)) =o[atTop] (fun _ : ℕ=>(Fintype.card Unit:ℝ)^2)) ∧
    ¬Normal (fun _ : ℕ=>unsignedRow (G.lapMatrix ℝ).charpoly) := by
  intro G
  refine ⟨IsTree.of_subsingleton.connected,by simp,?_,constant_row_not_normal _⟩
  simp [G]

end
end GraphPolyNormal.Graphs
