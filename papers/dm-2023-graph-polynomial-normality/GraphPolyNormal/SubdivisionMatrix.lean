import GraphPolyNormal.GraphMatrices
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace GraphPolyNormal.Subdivision
open Finset Matrix SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertex-to-edge incidence using only actual edges as columns. -/
def incidence : Matrix V ↥G.edgeSet ℝ := Matrix.of fun x e=>G.incMatrix ℝ x e.val

omit [Fintype V] in
theorem incidence_apply (v : V) (e : ↥G.edgeSet) :
    incidence G v e=if v∈e.val then 1 else 0 := by
  simp [incidence,incMatrix_apply',SimpleGraph.incidenceSet]

theorem incidence_product : incidence G*(incidence G)ᵀ=Graphs.signless G ℝ := by
  rw [Graphs.signless_incidence]
  ext i j
  simp only [mul_apply,transpose_apply,incidence,of_apply]
  have h := Fintype.sum_subtype_add_sum_subtype (fun e:Sym2 V=>e∈G.edgeSet)
    (fun e=>G.incMatrix ℝ i e*G.incMatrix ℝ j e)
  convert! h using 1
  have z : ∑e:{e:Sym2 V // e∉G.edgeSet},G.incMatrix ℝ i e.val*G.incMatrix ℝ j e.val=0 := by
    apply sum_eq_zero
    intro e _
    have ne : e.val∉G.incidenceSet i := fun hi=>e.property (incidenceSet_subset G i hi)
    simp [incMatrix_apply',ne]
  rw [z,add_zero]

private def signs (c : G.Coloring (Fin 2)) (i : V) : ℝ := if c i=0 then 1 else -1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem opposite (c : G.Coloring (Fin 2)) {i j : V} (h : G.Adj i j) :
    signs G c i*signs G c j= -1 := by
  have distinct := c.valid h
  unfold signs
  split_ifs with x y y <;> try norm_num
  · exact (distinct (x.trans y.symm)).elim
  · have u : c i=1 := by omega
    have v : c j=1 := by omega
    exact (distinct (u.trans v.symm)).elim

theorem signless_charpoly (c : G.Coloring (Fin 2)) :
    (Graphs.signless G ℝ).charpoly=(G.lapMatrix ℝ).charpoly := by
  let D := Matrix.diagonal (signs G c)
  have invol : D*D=1 := by
    rw [show D*D=Matrix.diagonal (fun i=>signs G c i*signs G c i) from diagonal_mul_diagonal ..]
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal,Matrix.one_apply,h,signs]
    split <;> norm_num
  have conj : D * (Graphs.signless G ℝ) * D=G.lapMatrix ℝ := by
    ext i j
    simp only [D,mul_diagonal,diagonal_mul,Graphs.signless,lapMatrix,Matrix.add_apply,Matrix.sub_apply]
    by_cases eq : i=j
    · subst j
      simp [degMatrix,SimpleGraph.adjMatrix,signs]; split <;> ring
    · by_cases h : G.Adj i j
      · simpa [degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal,eq,h] using opposite G c h
      · simp [degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal,eq,h]
  rw [←conj,charpoly_mul_comm,←mul_assoc,invol,one_mul]

theorem incidence_block_det (h : G.IsTree) (t : ℝ) :
    (fromBlocks (Matrix.scalar V t) (incidence G) (incidence G)ᵀ 1).det=(G.lapMatrix ℝ).charpoly.eval t := by
  obtain ⟨c⟩ := h.colorable_two
  rw [det_fromBlocks_one₂₂,incidence_product,←eval_charpoly,signless_charpoly G c]

end
end GraphPolyNormal.Subdivision
