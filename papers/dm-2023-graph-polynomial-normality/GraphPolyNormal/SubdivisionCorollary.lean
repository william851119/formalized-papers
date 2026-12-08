import GraphPolyNormal.SubdivisionMatching
import GraphPolyNormal.SubdivisionTransfer

namespace GraphPolyNormal.Subdivision
open Matrix Polynomial SimpleGraph Filter
open scoped Classical
noncomputable section

theorem tree_matching_reverse {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tree : G.IsTree) :
    matchingPolynomial (graph G)=(unsignedRow (G.lapMatrix ℝ).charpoly).reverse :=
  matching_reverse_of_eval G (determinant_matching G tree)

/-- Reversing the ascending power index gives the matching size. -/
theorem tree_matching_coeff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (tree : G.IsTree) {k:ℕ} (hk : k≤Fintype.card V) :
    (unsignedRow (G.lapMatrix ℝ).charpoly).coeff k=
      (matchingPolynomial (graph G)).coeff (Fintype.card V-k) :=
  coefficients_reversed G hk (tree_matching_reverse G tree)

theorem corollary4_3 {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)]
    (G : (n:ℕ)→SimpleGraph (V n)) [∀n,DecidableRel (G n).Adj]
    (tree : ∀n,(G n).IsTree) (grows : Tendsto (fun n=>Fintype.card (V n)) atTop atTop) :
    Normal (fun n=>matchingPolynomial (graph (G n))) :=
  normal_of_reversal G tree grows (fun n=>tree_matching_reverse _ (tree n))

end
end GraphPolyNormal.Subdivision
