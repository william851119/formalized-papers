import GraphPolyNormal.GraphApplications
import GraphPolyNormal.Subdivision
import GraphPolyNormal.Reciprocals

namespace GraphPolyNormal.Subdivision
open Matrix Polynomial SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem matching_reverse_of_eval
    (identity : ∀ t : ℝ,t≠0 → (G.lapMatrix ℝ).charpoly.eval t=
      t^(Fintype.card V)*(matchingPolynomial (graph G)).eval (-1/t)) :
    matchingPolynomial (graph G)=(unsignedRow (G.lapMatrix ℝ).charpoly).reverse := by
  let P := (G.lapMatrix ℝ).charpoly
  let Q := unsignedRow P
  have deg : P.natDegree=Fintype.card V := Matrix.charpoly_natDegree_eq_dim _
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro x hx
  have pos : 0<x := hx
  have ne : x⁻¹≠0 := inv_ne_zero pos.ne'
  letI := invertibleOfNonzero ne
  have rev : Q.reverse.eval x*(x⁻¹)^P.natDegree=Q.eval x⁻¹ := by
    simpa only [eval,invOf_eq_inv,inv_inv,unsignedRow_degree,Q] using
      eval₂_reverse_mul_pow (RingHom.id ℝ) x⁻¹ Q
  have signEval : Q.eval x⁻¹=(x⁻¹)^(Fintype.card V)*(matchingPolynomial (graph G)).eval x := by
    simp only [Q,unsignedRow,eval_mul,eval_C,eval_comp,eval_neg,eval_X,deg]
    rw [show P.eval (-x⁻¹)=_ from identity (-x⁻¹) (neg_ne_zero.mpr ne)]
    rw [show (-1:ℝ)/(-x⁻¹)=x by simp]
    rw [←mul_assoc,←mul_pow]
    simp
  change _=Q.reverse.eval x
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) ne)
  rw [←signEval,←rev,deg,mul_comm]

theorem coefficients_reversed {k : ℕ} (hk : k≤Fintype.card V)
    (rev : matchingPolynomial (graph G)=(unsignedRow (G.lapMatrix ℝ).charpoly).reverse) :
    (unsignedRow (G.lapMatrix ℝ).charpoly).coeff k =
      (matchingPolynomial (graph G)).coeff (Fintype.card V-k) := by
  rw [rev,coeff_reverse,unsignedRow_degree,Matrix.charpoly_natDegree_eq_dim,
    revAt_le (Nat.sub_le ..),Nat.sub_sub_self hk]

/-- The printed same-index formula already fails for the one-vertex tree at degree one. -/
theorem not_same_index_singleton :
    let T : SimpleGraph Unit := ⊥
    T.IsTree ∧ 1≤Fintype.card Unit ∧
      (unsignedRow (T.lapMatrix ℝ).charpoly).coeff 1 ≠ (matchingPolynomial (graph T)).coeff 1 := by
  intro T
  have lap : T.lapMatrix ℝ=0 := by ext i j; cases i; cases j; simp [T,lapMatrix,degMatrix,adjMatrix]
  have empty : (graph T).edgeFinset=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    have no (f : ↥T.edgeSet) : False := by have hf := f.property; simp [T] at hf
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl v =>
        cases y with
        | inl w => simp [graph]
        | inr f => exact (no f).elim
      | inr f => exact (no f).elim
  refine ⟨IsTree.of_subsingleton,by simp,?_⟩
  rw [lap,charpoly_zero,matching_one,empty]
  simp [unsignedRow]

end
end GraphPolyNormal.Subdivision
