import KKEntropy.ProjectionNodes
import KKEntropy.Joints.Configuration

namespace KKEntropy.Questions
open Finset Polynomial Higher.Induced
open scoped Classical Polynomial
noncomputable section
variable {V : Type*} [DecidableEq V] {d : ℕ} {e : V ↪ ℝ}

/-- Evaluation preserves the independence of the chosen deletion directions.
Their common factor has no root at a test coordinate. The residual
polynomials have degree d−1 and are diagonal at the d deleted vertices. -/
theorem projected_independent (N : EvaluationNodes e d) (D I : Finset V)
    (sub : I⊆D) (v : Fin d ≃ I) :
    LinearIndependent ℝ (fun i (j : Fin d) => (point e (D.erase (v i).val)).eval (N.node j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a zero i
  let f (l : Fin d) := point e (I.erase (v l).val)
  let g := ∑ l,a l • f l
  have size : I.card=d := by simpa using Fintype.card_congr v.symm
  have degree : g.natDegree<d := by
    have bound : g.natDegree≤d-1 :=
      natDegree_sum_le_of_forall_le univ _ (fun l _ => (natDegree_smul_le ..).trans (by
        dsimp [f]; rw [point_degree,card_erase_of_mem (v l).property,size]))
    have := i.isLt
    omega
  have test (j : Fin d) : g.eval (N.node j)=0 := by
    have hz := congrFun zero j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
    simp_rw [vertex_split e sub (v _).property,eval_mul] at hz
    have nz : (point e (D\I)).eval (N.node j)≠0 := by
      simp only [point,eval_prod,eval_sub,eval_X,eval_C,ne_eq,Finset.prod_eq_zero_iff,sub_eq_zero]
      exact fun ⟨u,_,bad⟩ => N.avoid j u bad
    have product : (point e (D\I)).eval (N.node j)*g.eval (N.node j)=0 := by
      dsimp only [g]
      rw [eval_finsetSum,mul_sum]
      simp only [eval_smul,smul_eq_mul]
      simpa only [f,mul_left_comm] using hz
    exact (mul_eq_zero.mp product).resolve_left nz
  have gz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero g N.injective test (by simpa)
  have diag := congrArg (Polynomial.eval (e (v i).val)) gz
  dsimp only [g] at diag
  simp only [eval_finsetSum,eval_smul,smul_eq_mul,eval_zero] at diag
  rw [sum_eq_single i] at diag
  · exact (mul_eq_zero.mp diag).resolve_right (fun zero => notMem_erase _ _ ((point_vanishes ..).mp zero))
  · intro j _ ne
    have diff : (v i).val≠(v j).val := fun eq => ne ((v.injective (Subtype.ext eq)).symm)
    rw [show (f j).eval (e (v i).val)=0 from (point_vanishes ..).mpr (mem_erase.mpr ⟨diff,(v i).property⟩),mul_zero]
  · simp

/-- The projected generically induced joints configuration of a partial shadow.
Point and line indices are precisely the original sets and facets. -/
def projectedConfiguration [Fintype V] {k : ℕ} {A H : Finset (Finset V)} (hd : 0<d)
    (M : Marking A k d) (good : ∀ D v,v∈M.mark D → D.val.erase v∈H) :
    Joints.Configuration ℝ A H d := by
  let t := parameters V
  let N := evaluationNodes t d
  let v (D : A) := (Fintype.equivFinOfCardEq (show Fintype.card ↥(M.mark D)=d by simp [M.marked])).symm
  refine
    { point := fun D j => (point t D.val).eval (N.node j)
      distinct := fun D E eq => Subtype.ext (N.separates ⟨0,hd⟩ (congrFun eq ⟨0,hd⟩))
      base := fun E j => N.node j*(point t E.val).eval (N.node j)
      direction := fun E j => (point t E.val).eval (N.node j)
      pick := fun D i => ⟨D.val.erase (v D i).val,good D _ (v D i).property⟩
      incident := ?_
      independent := fun D => projected_independent N D.val (M.mark D) (M.sub D) (v D) }
  intro D i
  refine ⟨-t (v D i).val,?_⟩
  funext j
  have pol : point t D.val=(X-C (t (v D i).val))*point t (D.val.erase (v D i).val) := by
    rw [mul_comm]; exact (prod_erase_mul D.val _ (M.sub D (v D i).property)).symm
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pol,eval_mul,eval_sub,eval_X,eval_C]
  ring

end
end KKEntropy.Questions
