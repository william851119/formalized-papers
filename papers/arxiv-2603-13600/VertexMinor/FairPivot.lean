import VertexMinor.Blocks
import VertexMinor.PivotFormula
import VertexMinor.FairRank

namespace VertexMinor.Fair
open Matrix Finset SimpleGraph EvenDegeneracy.Random Kernel
open scoped Classical
noncomputable section
variable {U W V : Type*} [Fintype W] [DecidableEq W]

/-- Enumerate just the pivots selected by one mask. -/
def ordering (S : Finset W) : Fin (Fintype.card S) ↪ W :=
  (Fintype.equivFin S).symm.toEmbedding.trans (Function.Embedding.subtype _)

def selectedBlock (B : SimpleGraph W) (S : Finset W) : Matrix S S F₂ :=
  (pivotMatrix (B.comap (ordering S))).submatrix (Fintype.equivFin S) (Fintype.equivFin S)

def paddedBlock (B : SimpleGraph W) (S : Finset W) := pad S (selectedBlock B S)

omit [Fintype W] in
theorem selected_unit (B : SimpleGraph W) (S : Finset W) : IsUnit (selectedBlock B S) :=
  (Matrix.isUnit_submatrix_equiv ..).mpr (pivotMatrix_unit _)

omit [Fintype W] in
theorem padded_symm (B : SimpleGraph W) (S : Finset W) : (paddedBlock B S).IsSymm :=
  pad_symm S ((pivotMatrix_symm _).submatrix _)

theorem bits_after_mask (e : U⊕W ≃ V) (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→F₂)
    (S : Finset W) {x y : U} (xy : x≠y) :
    of_adj (atVertices (Blocks.assemble e A B X) (pivotList ((ordering S).trans (Blocks.right e))))
      (Blocks.left e x) (Blocks.left e y) = of_adj A x y +
        (fun j=>X (x,j)) ⬝ᵥ (paddedBlock B S *ᵥ fun j=>X (y,j)) := by
  let G := Blocks.assemble e A B X
  let w := (ordering S).trans (Blocks.right e)
  have dis (z : U) (i : Fin (Fintype.card S)) : Blocks.left e z≠w i := by
    simp [w,Blocks.left,Blocks.right]
  have inside : G.comap w=B.comap (ordering S) := by
    change (G.comap (Blocks.right e)).comap (ordering S)=_
    rw [Blocks.assemble_right]
  have init : of_adj G (Blocks.left e x) (Blocks.left e y)=of_adj A x y := by
    change of_adj (G.comap (Blocks.left e)) x y=_
    rw [Blocks.assemble_left]
  have cross' (z : U) : cross G (Blocks.left e z) w=fun i=>X (z,ordering S i) := by
    funext i
    exact Blocks.assemble_cross ..
  have h := pivot_dot G w (Blocks.left e x) (Blocks.left e y) ((Blocks.left e).injective.ne xy) (dis x) (dis y)
  rw [gram,inside,init,cross',cross'] at h
  refine h.trans (congrArg (of_adj A x y+·) ?_)
  rw [paddedBlock,pad_dot,selectedBlock,submatrix_mulVec_equiv]
  simp only [dotProduct,Function.comp_apply]
  simpa [ordering,Function.comp_def] using (Equiv.sum_comp (Fintype.equivFin S) (fun j=>X (x,ordering S j)*
    ((pivotMatrix (B.comap (ordering S))) *ᵥ fun i=>X (y,ordering S i)) j)).symm

theorem two_mask_rank (B : SimpleGraph W) (S T : Finset W) :
    (S\T).card+(T\S).card≤(paddedBlock B S-paddedBlock B T).rank :=
  pivot_difference_rank _ _ _ _ (selected_unit B S) (selected_unit B T)

end
end VertexMinor.Fair
