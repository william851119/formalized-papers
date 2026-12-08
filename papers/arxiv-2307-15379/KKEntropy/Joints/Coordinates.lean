import KKEntropy.Joints.Axis
import KKEntropy.Joints.Configuration
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Joint coordinates for polynomial interpolation. The pullback calculation
extends the finite-field change of coordinates in the Kakeya package
(`Kakeya/AffineMultiplicity.lean`) to arbitrary fields. -/

namespace KKEntropy.Joints
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
universe u
variable {K : Type u} [Field K] {d : ℕ}

private def coordinate (A : (Fin d → K) →ᵃ[K] (Fin d → K)) (j : Fin d) : Poly (Fin d) K :=
  C (A 0 j) + ∑ i, C (A.linear (axis i) j) * X i

private theorem coordinate_eval (A : (Fin d → K) →ᵃ[K] (Fin d → K)) (p : Fin d → K) (j : Fin d) :
    eval p (coordinate A j) = A p j := by
  have vec : (∑ i, p i • (axis i : Fin d → K)) = p := by
    funext k
    simp [axis,Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
  have linear := congrArg (fun v => A.linear v j) vec
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at linear
  have affine := congrFun (A.map_vadd (0 : Fin d → K) p) j
  change A (p+0) j = A.linear p j+A 0 j at affine
  simp only [add_zero] at affine
  simp only [coordinate,map_add,map_sum,map_mul,eval_C,eval_X]
  rw [affine,← linear,add_comm]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_comm ..)

private def substitute (A : (Fin d → K) →ᵃ[K] (Fin d → K)) :
    Poly (Fin d) K →ₐ[K] Poly (Fin d) K := aeval (coordinate A)

private theorem evaluate_substitute (A : (Fin d → K) →ᵃ[K] (Fin d → K)) (p : Fin d → K) :
    (eval p).comp (substitute A).toRingHom = eval (A p) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [substitute]
  · intro j
    simp [substitute,coordinate_eval]

private theorem degree_coordinate (A : (Fin d → K) →ᵃ[K] (Fin d → K)) (j : Fin d) :
    (coordinate A j).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simp)

private theorem degree_substitute (A : (Fin d → K) →ᵃ[K] (Fin d → K)) (f : Poly (Fin d) K) :
    (substitute A f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [monomial_eq,Finsupp.prod_fintype a _ (fun _ => pow_zero _),map_mul,map_prod]
  apply (totalDegree_mul ..).trans
  simp only [substitute,aeval_C,algebraMap_eq,totalDegree_C,Nat.zero_add,map_pow,aeval_X]
  calc
    _ ≤ ∑ j, ((coordinate A j)^(a j)).totalDegree := totalDegree_finsetProd univ _
    _ ≤ ∑ j, a j := sum_le_sum fun j _ =>
      (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (a j) (degree_coordinate A j))
    _ ≤ _ := by rw [← Finsupp.degree_eq_sum]; exact le_totalDegree ha

private theorem affine_detect (f : Poly (Fin d) K) (degree : f.totalDegree≤1)
    (values : ∀ p, eval p f=0) : f=0 := by
  classical
  cases finite_or_infinite K with
  | inr infinite =>
    exact MvPolynomial.funext (fun p => by rw [values,map_zero])
  | inl finite =>
    letI := Fintype.ofFinite K
    let e : Fin d ≃ ULift.{u} (Fin d) := Equiv.ulift.symm
    apply (renameEquiv K e).injective
    rw [map_zero,renameEquiv_apply]
    apply MvPolynomial.eq_zero_of_eval_eq_zero _ K
    · intro p
      rw [eval_rename]
      exact values _
    · apply (mem_restrictDegree_iff_sup ..).mpr
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← degreeOf_def,degreeOf_rename_of_injective e.injective]
      have q := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K)
      exact (degreeOf_le_totalDegree _ _).trans (degree.trans (by omega))

private theorem inverse_substitute (A : (Fin d → K) ≃ᵃ[K] (Fin d → K)) :
    (substitute A.toAffineMap).comp (substitute A.symm.toAffineMap) = AlgHom.id K _ := by
  ext1 j
  simp only [AlgHom.comp_apply,AlgHom.id_apply]
  rw [show substitute A.symm.toAffineMap (X j)=coordinate A.symm.toAffineMap j by simp [substitute]]
  apply sub_eq_zero.mp
  apply affine_detect
  · exact (totalDegree_sub ..).trans (max_le
      ((degree_substitute ..).trans (degree_coordinate ..)) (by simp))
  · intro p
    have ev := DFunLike.congr_fun (evaluate_substitute A.toAffineMap p) (coordinate A.symm.toAffineMap j)
    change eval p (substitute A.toAffineMap _) = eval (A p) _ at ev
    rw [map_sub,ev,eval_X,coordinate_eval]
    simp

/-- Pullback by an invertible affine map over the field of the configuration. -/
def pull (A : (Fin d → K) ≃ᵃ[K] (Fin d → K)) : Poly (Fin d) K ≃ₐ[K] Poly (Fin d) K :=
  AlgEquiv.ofAlgHom (substitute A.toAffineMap) (substitute A.symm.toAffineMap)
    (inverse_substitute A) (inverse_substitute A.symm)

theorem degree_pull (A : (Fin d → K) ≃ᵃ[K] (Fin d → K)) (f : Poly (Fin d) K) :
    (pull A f).totalDegree≤f.totalDegree := degree_substitute _ _

theorem vanishes_pull (A : (Fin d → K) ≃ᵃ[K] (Fin d → K)) (p : Fin d → K) (m : ℕ)
    (f : Poly (Fin d) K) : Vanishes m p (pull A f) ↔ Vanishes m (A p) f :=
  vanishes_change_coordinates _ _ _ (evaluate_substitute _ _) m f

namespace Configuration
variable {P L : Type*} (C : Configuration K P L d)

private def basis (p : P) := basisOfPiSpaceOfLinearIndependent (C.independent p)

/-- An affine chart at a joint sends the i-th standard axis to its i-th marked line. -/
def chart (p : P) : (Fin d → K) ≃ᵃ[K] (Fin d → K) :=
  (C.basis p).equivFun.symm.toAffineEquiv.trans (AffineEquiv.constVAdd K _ (C.point p))

theorem chart_axis (p : P) (i : Fin d) (t : K) :
    C.chart p (linePoint 0 (axis i) t)=C.point p + t • C.direction (C.pick p i) := by
  have e : (C.basis p).equivFun.symm (axis i) = C.direction (C.pick p i) := by
    apply (C.basis p).equivFun.injective
    have self : C.basis p i = C.direction (C.pick p i) :=
      congrFun (coe_basisOfPiSpaceOfLinearIndependent (C.independent p)) i
    rw [← self,LinearEquiv.apply_symm_apply]
    funext j
    simp [axis,Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  have param : linePoint (0 : Fin d → K) (axis i) t = t • axis i := by
    funext j
    simp [linePoint,Pi.smul_apply]
  change C.point p + (C.basis p).equivFun.symm _ = _
  rw [param,map_smul,e]

@[simp] theorem chart_zero (p : P) : C.chart p 0=C.point p := by
  change C.point p + (C.basis p).equivFun.symm 0 = _
  rw [map_zero,add_zero]

end Configuration
end
end KKEntropy.Joints
