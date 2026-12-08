import TightJoints.SetTheory.Nodes
import KKEntropy.Joints.Configuration

namespace TightJoints.SetTheory.Projected
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Field K] [DecidableEq V] {d : ℕ} {e : V ↪ K}

private theorem vertex_split {D I : Finset V} (sub : I⊆D) {v : V} (hv : v∈I) :
    vertex e (D.erase v)=vertex e (D\I)*vertex e (I.erase v) := by
  have eq : D.erase v=(D\I)∪(I.erase v) := by ext; grind
  rw [eq,vertex,prod_union (disjoint_left.mpr (by intro x hx hy; grind))]
  rfl

/-- Evaluation preserves the independence of the chosen deletion directions.
Their common factor has no root at a test coordinate. The residual
polynomials have degree d−1 and are diagonal at the d deleted vertices. -/
theorem projected_independent (N : Nodes e d) (D I : Finset V)
    (sub : I⊆D) (v : Fin d ≃ I) :
    LinearIndependent K (fun i (j : Fin d) => (vertex e (D.erase (v i).val)).eval (N.node j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a zero i
  let f (l : Fin d) := vertex e (I.erase (v l).val)
  let g := ∑ l,a l • f l
  have size : I.card=d := by simpa using Fintype.card_congr v.symm
  have degree : g.natDegree<d := by
    have bound : g.natDegree≤d-1 :=
      natDegree_sum_le_of_forall_le univ _ (fun l _ => (natDegree_smul_le ..).trans (by
        dsimp [f]; rw [degree_vertex,card_erase_of_mem (v l).property,size]))
    have := i.isLt
    omega
  have test (j : Fin d) : g.eval (N.node j)=0 := by
    have hz := congrFun zero j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
    simp_rw [vertex_split sub (v _).property,eval_mul] at hz
    have nz : (vertex e (D\I)).eval (N.node j)≠0 := by
      simp only [vertex,eval_prod,eval_sub,eval_X,eval_C,ne_eq,Finset.prod_eq_zero_iff,sub_eq_zero]
      exact fun ⟨u,_,bad⟩ => N.avoid j u bad
    have product : (vertex e (D\I)).eval (N.node j)*g.eval (N.node j)=0 := by
      dsimp only [g]
      rw [eval_finsetSum,mul_sum]
      simp only [eval_smul,smul_eq_mul]
      simpa only [f,mul_left_comm] using hz
    exact (mul_eq_zero.mp product).resolve_left nz
  have gz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero g N.node.injective test (by simpa)
  have diag := congrArg (Polynomial.eval (e (v i).val)) gz
  dsimp only [g] at diag
  simp only [eval_finsetSum,eval_smul,smul_eq_mul,eval_zero] at diag
  rw [sum_eq_single i] at diag
  · exact (mul_eq_zero.mp diag).resolve_right (fun zero => notMem_erase _ _ ((zero_vertex ..).mp zero))
  · intro j _ ne
    have diff : (v i).val≠(v j).val := fun eq => ne ((v.injective (Subtype.ext eq)).symm)
    rw [show (f j).eval (e (v i).val)=0 from (zero_vertex ..).mpr (mem_erase.mpr ⟨diff,(v i).property⟩),mul_zero]
  · simp

end

end TightJoints.SetTheory.Projected
