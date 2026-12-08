import KKEntropy.Joints.Coordinates
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
universe u
variable {K : Type u} [Field K] {d : ℕ}
abbrev AffineChart (K : Type*) [Field K] (d : ℕ) := (Fin d→K) ≃ᵃ[K] (Fin d→K)

theorem pull_X (A : AffineChart K d) (i : Fin d) : pull A (X i)=
    C (A 0 i)+∑j,C (A.linear (axis j) i)*X j := by
  change aeval _ (X i)=_
  rw [aeval_X]
  rfl

theorem eval_pull (A : AffineChart K d) (x : Fin d→K) (f : Poly (Fin d) K) :
    eval x (pull A f)=eval (A x) f := by
  have e : (eval x).comp (pull A).toRingEquiv.toRingHom=eval (A x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval x (pull A (algebraMap K _ c))=_
      rw [AlgEquiv.commutes,algebraMap_eq,eval_C,eval_C]
    · intro i
      change eval x (pull A (X i))=_
      rw [pull_X,eval_X,map_add,eval_C,map_sum]
      simp only [map_mul,eval_C,eval_X]
      have decomp : (∑j,x j • (axis j : Fin d→K))=x := by
        funext k; simp [axis,Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
      have lin := congrArg (fun z => A.linear z i) decomp
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at lin
      have aff := congrFun (A.toAffineMap.map_vadd (0 : Fin d→K) x) i
      change A (x+0) i=A.linear x i+A 0 i at aff
      simp only [add_zero] at aff
      rw [aff,add_comm,←lin]
      exact congrArg (· + A 0 i) (sum_congr rfl (fun _ _ => mul_comm ..))
  exact DFunLike.congr_fun e f

private theorem affine_zero (f : Poly (Fin d) K) (deg : f.totalDegree≤1)
    (ev : ∀x,eval x f=0) : f=0 := by
  classical
  cases finite_or_infinite K with
  | inr infinite => exact MvPolynomial.funext (fun x => by rw [ev,map_zero])
  | inl finite =>
    letI := Fintype.ofFinite K
    let e : Fin d ≃ ULift.{u} (Fin d) := Equiv.ulift.symm
    apply (renameEquiv K e).injective
    rw [map_zero,renameEquiv_apply]
    apply MvPolynomial.eq_zero_of_eval_eq_zero _ K
    · intro x; rw [eval_rename]; exact ev _
    · apply (mem_restrictDegree_iff_sup ..).mpr
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [←degreeOf_def,degreeOf_rename_of_injective e.injective]
      exact (degreeOf_le_totalDegree _ _).trans (deg.trans (by
        have h := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)
        omega))

theorem pull_trans (A B : AffineChart K d) (f : Poly (Fin d) K) :
    pull A (pull B f)=pull (A.trans B) f := by
  have h : (pull A).toAlgHom.comp (pull B).toAlgHom=(pull (A.trans B)).toAlgHom := by
    ext1 i
    change pull A (pull B (X i))=pull (A.trans B) (X i)
    apply sub_eq_zero.mp
    apply affine_zero
    · apply (totalDegree_sub ..).trans (max_le _ _)
      · exact (degree_pull ..).trans ((degree_pull ..).trans (by simp))
      · exact (degree_pull ..).trans (by simp)
    · intro x; rw [map_sub,eval_pull,eval_pull,eval_pull]; exact sub_self _
  exact DFunLike.congr_fun h f

theorem pull_translation (v : Fin d→K) (f : Poly (Fin d) K) :
    pull (AffineEquiv.constVAdd K _ v) f=shift v f := by
  have h : (pull (AffineEquiv.constVAdd K _ v)).toAlgHom=(shift v).toAlgHom := by
    ext1 i
    change pull _ (X i)=shift v (X i)
    rw [pull_X]
    simp [axis,Pi.single_apply,shift]
  exact DFunLike.congr_fun h f

end
end TightJoints.Structural
