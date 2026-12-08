import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace GraphPolyNormal.Graphs
open Finset Matrix Polynomial SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def signless (R : Type*) [Semiring R] : Matrix V V R := G.degMatrix R+G.adjMatrix R

theorem signless_incidence (R : Type*) [Semiring R] :
    signless G R=G.incMatrix R*(G.incMatrix R)ᵀ := by
  rw [G.incMatrix_mul_transpose]
  ext a b
  by_cases eq : a=b
  · subst b; simp [signless,SimpleGraph.degMatrix,SimpleGraph.adjMatrix]
  · simp [signless,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal,eq]

theorem signless_pos : (signless G ℝ).PosSemidef := by
  rw [signless_incidence]
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (G.incMatrix ℝ)

theorem lap_trace : (G.lapMatrix ℝ).trace=2*G.edgeFinset.card := by
  have diag (x : V) : G.lapMatrix ℝ x x=G.degree x := by
    simp [lapMatrix,degMatrix,SimpleGraph.adjMatrix]
  simp only [Matrix.trace,Matrix.diag,diag,←Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

theorem signless_trace : (signless G ℝ).trace=2*G.edgeFinset.card := by
  have diag (x : V) : signless G ℝ x x=G.degree x := by
    simp [signless,degMatrix,SimpleGraph.adjMatrix]
  simp only [Matrix.trace,Matrix.diag,diag,←Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]

theorem lap_integral : (G.lapMatrix ℤ).map (Int.castRingHom ℝ)=G.lapMatrix ℝ := by
  ext a b
  by_cases e : a=b <;> by_cases h : G.Adj a b <;>
    simp [lapMatrix,degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal,e,h]

theorem signless_integral : (signless G ℤ).map (Int.castRingHom ℝ)=signless G ℝ := by
  ext a b
  by_cases e : a=b <;> by_cases h : G.Adj a b <;>
    simp [signless,degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal,e,h]


theorem spectral_zero (A : Matrix V V ℝ) (ps : A.IsHermitian) :
    A.charpoly.rootMultiplicity 0=Fintype.card {i // ps.eigenvalues i=0} := by
  classical
  rw [←Polynomial.count_roots,ps.roots_charpoly_eq_eigenvalues]
  simp [Multiset.count_map,Fintype.card_subtype,eq_comm,Finset.card]

theorem spectral_nullity (A : Matrix V V ℝ) (ps : A.IsHermitian) :
    A.charpoly.rootMultiplicity 0=Module.finrank ℝ A.mulVecLin.ker := by
  rw [spectral_zero A ps]
  have rn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have part := Fintype.card_subtype_compl (fun i=>ps.eigenvalues i=0)
  have rk := ps.rank_eq_card_non_zero_eigs
  change Module.finrank ℝ (LinearMap.range A.mulVecLin)=_ at rk
  simp only [Module.finrank_pi] at rn
  have bound := Fintype.card_subtype_le (fun i=>ps.eigenvalues i=0)
  rw [rk] at rn
  have same : Fintype.card {i // ps.eigenvalues i ≠ 0}=Fintype.card {i // ¬ ps.eigenvalues i = 0} := Fintype.card_congr (Equiv.refl _)
  rw [same,part] at rn
  omega

/-- A vector killed by the Laplacian is recovered from its values at one
representative per component. -/
def lapComponentValues :
    (G.lapMatrix ℝ).mulVecLin.ker ≃ₗ[ℝ] (G.ConnectedComponent→ℝ) where
  toFun x c := x.val c.out
  invFun f := ⟨fun v=>f (G.connectedComponentMk v),by
    apply (G.lapMatrix_mulVec_eq_zero_iff_forall_adj).mpr
    intro i j adj
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj adj]⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp x.property _ _
      (ConnectedComponent.exact (G.connectedComponentMk v).out_eq)
  right_inv f := by funext c; exact congrArg f c.out_eq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lap_zero :
    (G.lapMatrix ℝ).charpoly.rootMultiplicity 0=Nat.card G.ConnectedComponent := by
  classical
  rw [spectral_nullity _ (G.isHermitian_lapMatrix ℝ),(lapComponentValues G).finrank_eq,
    Module.finrank_pi,Nat.card_eq_fintype_card]

theorem incidence_row (a b : V) (x : V→ℝ) :
    ((G.incMatrix ℝ)ᵀ *ᵥ x) s(a,b)=if G.Adj a b then x a+x b else 0 := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, incMatrix_apply',ite_mul,one_mul,zero_mul]
  by_cases h : G.Adj a b
  · rw [if_pos h]
    have eq : univ.filter (fun v=>s(a,b)∈G.incidenceSet v)={a,b} := by
      ext; simp [mk'_mem_incidenceSet_iff,h,eq_comm]
    rw [←sum_filter,eq]; simp [h.ne]
  · simp [mk'_mem_incidenceSet_iff,h]

theorem signless_ker_iff (x : V→ℝ) :
    x∈(signless G ℝ).mulVecLin.ker ↔ ∀a b,G.Adj a b→x a = -x b := by
  rw [signless_incidence]
  have ker := Matrix.ker_mulVecLin_transpose_mul_self (G.incMatrix ℝ)ᵀ
  rw [transpose_transpose] at ker
  rw [ker,LinearMap.mem_ker]
  change ((G.incMatrix ℝ)ᵀ *ᵥ x)=0 ↔ _
  constructor
  · intro zero a b hab
    have val := congrFun zero s(a,b)
    simpa [incidence_row,hab,add_eq_zero_iff_eq_neg] using val
  · intro alt; ext e; induction e using Sym2.ind with
    | _ a b=>by_cases h : G.Adj a b
             · simp [incidence_row,h,alt a b h]
             · simp [incidence_row,h]

end
end GraphPolyNormal.Graphs
