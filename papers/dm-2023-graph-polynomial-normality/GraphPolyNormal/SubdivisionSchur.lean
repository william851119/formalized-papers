import GraphPolyNormal.SubdivisionMatrix
import GraphPolyNormal.Subdivision

namespace GraphPolyNormal.Subdivision
open Matrix SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem subdivision_blocks (t : ℝ) :
    ForestDet.matrix (graph G) (diagWeight (G:=G) t)=
      fromBlocks (Matrix.scalar V t) (incidence G) (incidence G)ᵀ 1 := by
  apply Matrix.ext
  intro i j
  rcases i with v|e <;> rcases j with w|f
  · rw [fromBlocks_apply₁₁,ForestDet.matrix,Matrix.of_apply]
    by_cases h : v=w <;> simp [h,diagWeight,graph,Matrix.scalar,Matrix.diagonal]
  · rw [fromBlocks_apply₁₂,ForestDet.matrix,Matrix.of_apply,incidence_apply]
    simp [graph]
  · rw [fromBlocks_apply₂₁,ForestDet.matrix,Matrix.of_apply,transpose_apply,incidence_apply]
    simp [graph]
  · rw [fromBlocks_apply₂₂,ForestDet.matrix,Matrix.of_apply,Matrix.one_apply]
    by_cases h : e=f <;> simp [h,diagWeight,graph]

theorem subdivision_det (tree : G.IsTree) (t : ℝ) :
    (ForestDet.matrix (graph G) (diagWeight (G:=G) t)).det=(G.lapMatrix ℝ).charpoly.eval t := by
  rw [subdivision_blocks,incidence_block_det G tree]

end
end GraphPolyNormal.Subdivision
