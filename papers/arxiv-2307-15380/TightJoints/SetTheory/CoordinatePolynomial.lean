import TightJoints.Curves.Affine
import TightJoints.Varieties.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Polynomial

namespace TightJoints.SetTheory.Coordinate
open Curves KKEntropy.Joints MvPolynomial Finset Module
open scoped Classical
noncomputable section
universe u
variable {K : Type u} [Field K] {d k l : ℕ}

def linearPolynomial (A : Point k K→ᵃ[K] Point d K) (j : Fin d) : Ambient k K :=
  C (A 0 j)+∑ i,C (A.linear (axis i) j)*X i

def substitute (A : Point k K→ᵃ[K] Point d K) : Ambient d K →ₐ[K] Ambient k K :=
  aeval (linearPolynomial A)

theorem vector_sum (v : Point k K) : (∑ i, v i • axis i)=v := by
  funext j
  simp [axis,Finset.sum_apply,Pi.single_apply,Pi.smul_apply]

theorem eval_linearPolynomial (A : Point k K→ᵃ[K] Point d K) (q : Point k K) (j : Fin d) :
    eval q (linearPolynomial A j)=A q j := by
  have linear := congrArg (fun v => A.linear v j) (vector_sum q)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at linear
  have aff := congrFun (A.map_vadd (0:Point k K) q) j
  change A (q+0) j = A.linear q j+A 0 j at aff
  simp only [add_zero] at aff
  simp only [linearPolynomial,map_add,map_sum,map_mul,eval_C,eval_X]
  rw [aff,←linear,add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem eval_substitute (A : Point k K→ᵃ[K] Point d K) (q : Point k K) (f : Ambient d K) :
    eval q (substitute A f)=eval (A q) f := by
  suffices (eval q).comp (substitute A).toRingHom = eval (A q) from DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro c; simp [substitute]
  · intro j; simp [substitute,eval_linearPolynomial]

theorem degree_linearPolynomial (A : Point k K→ᵃ[K] Point d K) (j : Fin d) :
    (linearPolynomial A j).totalDegree≤1 := by
  apply (totalDegree_add ..).trans (max_le (by simp) ?_)
  exact totalDegree_finsetSum_le (fun i _ => (totalDegree_mul ..).trans (by simp))

theorem degree_substitute (A : Point k K→ᵃ[K] Point d K) (f : Ambient d K) :
    (substitute A f).totalDegree≤f.totalDegree := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro b hb
  rw [monomial_eq,Finsupp.prod_fintype b _ (fun _ => pow_zero _),map_mul,map_prod]
  apply (totalDegree_mul ..).trans
  simp only [substitute,aeval_C,algebraMap_eq,totalDegree_C,Nat.zero_add,map_pow,aeval_X]
  calc _ ≤ ∑ j,((linearPolynomial A j)^(b j)).totalDegree := totalDegree_finsetProd univ _
       _ ≤ ∑ j,b j := sum_le_sum fun j _ => (totalDegree_pow ..).trans
         (by simpa using Nat.mul_le_mul_left (b j) (degree_linearPolynomial A j))
       _ ≤ _ := by rw [←Finsupp.degree_eq_sum]; exact le_totalDegree hb

/-- Degree-one formal polynomials are determined by their values on affine
space over every field, including finite fields. -/
theorem affine_ext {f g : Ambient k K} (df : f.totalDegree≤1) (dg : g.totalDegree≤1)
    (values : ∀q,eval q f=eval q g) : f=g := by
  apply sub_eq_zero.mp
  let h := f-g
  have dh : h.totalDegree≤1 := (totalDegree_sub ..).trans (max_le df dg)
  have vh (q : Point k K) : eval q h=0 := by simp [h,values q]
  cases finite_or_infinite K with
  | inr infinite => exact MvPolynomial.funext fun q => (vh q).trans (map_zero _).symm
  | inl finite =>
    letI := Fintype.ofFinite K
    let e : Fin k ≃ ULift.{u} (Fin k) := Equiv.ulift.symm
    apply (renameEquiv K e).injective
    rw [map_zero,renameEquiv_apply]
    apply MvPolynomial.eq_zero_of_eval_eq_zero _ K
    · intro q; rw [eval_rename]; exact vh _
    · apply (mem_restrictDegree_iff_sup ..).mpr
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [←degreeOf_def,degreeOf_rename_of_injective e.injective]
      have two := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)
      exact (degreeOf_le_totalDegree _ _).trans (dh.trans (by omega))

theorem substitute_left_inverse (A : Point k K→ᵃ[K] Point d K) (B : Point d K→ᵃ[K] Point k K)
    (left : Function.LeftInverse B A) : (substitute A).comp (substitute B)=AlgHom.id K _ := by
  ext1 j
  change substitute A (substitute B (X j))=X j
  apply affine_ext ((degree_substitute ..).trans ((degree_substitute ..).trans (by simp))) (by simp)
  intro q
  rw [eval_substitute,eval_substitute,left]

end
end TightJoints.SetTheory.Coordinate
