import GraphPolyNormal.ForestMatching
import GraphPolyNormal.SubdivisionSchur
import GraphPolyNormal.SubdivisionSparse

namespace GraphPolyNormal.Subdivision
open Finset Matrix SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem determinant_matching (tree : G.IsTree) (t : ℝ) (ht : t≠0) :
    (G.lapMatrix ℝ).charpoly.eval t =
      t^(Fintype.card V)*(matchingPolynomial (graph G)).eval (-1/t) := by
  classical
  let M := ForestDet.matrix (graph G) (diagWeight (G:=G) t)
  let e : ↥(univ : Finset (V ⊕ ↥G.edgeSet)) ≃ (V ⊕ ↥G.edgeSet) :=
    { toFun := Subtype.val, invFun := fun x=>⟨x,mem_univ x⟩,
      left_inv := fun _=>rfl, right_inv := fun _=>rfl }
  have full : ForestDet.minor M univ=M.det := det_submatrix_equiv_self e M
  have product : (∏x : V ⊕ ↥G.edgeSet,diagWeight (G:=G) t x)=t^(Fintype.card V) := by
    simp [Fintype.prod_sum_type,diagWeight]
  have h := ForestDet.matching_minor (graph G) (diagWeight (G:=G) t) t ht
    (fun adj=>edge_weight t adj) (sparse G tree.isAcyclic) univ
  rw [←subdivision_det G tree t,←full,←product,←Match.on_univ]
  exact h

end
end GraphPolyNormal.Subdivision
