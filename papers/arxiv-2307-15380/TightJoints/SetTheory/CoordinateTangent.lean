import TightJoints.SetTheory.CoordinateVariety

namespace TightJoints.SetTheory.Coordinate
open Curves Varieties KKEntropy.Joints MvPolynomial Finset Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {k d : ℕ}

def derivative (p v : Point d K) : Ambient d K →ₗ[K] K :=
  ∑ i,v i • (aeval p).toLinearMap.comp (pderiv i).toLinearMap

theorem derivative_apply (p v : Point d K) (f : Ambient d K) :
    derivative p v f = ∑ i,v i * eval p (pderiv i f) := by
  simp [derivative,smul_eq_mul]

@[simp] theorem derivative_C (p v : Point d K) (c : K) : derivative p v (C c)=0 := by
  simp [derivative_apply]

@[simp] theorem derivative_X (p v : Point d K) (j : Fin d) : derivative p v (X j)=v j := by
  rw [derivative_apply]
  rw [sum_eq_single j]
  · simp
  · intro i _ ne; simp [pderiv_X_of_ne ne.symm]
  · simp

theorem derivative_mul (p v : Point d K) (f g : Ambient d K) :
    derivative p v (f*g)=derivative p v f * eval p g + eval p f * derivative p v g := by
  simp only [derivative_apply,Derivation.leibniz,smul_eq_mul,map_add,map_mul,mul_add,sum_add_distrib,
    sum_mul,mul_sum]
  rw [add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem derivative_linearPolynomial (A : Point k K→ᵃ[K] Point d K) (q v : Point k K) (j : Fin d) :
    derivative q v (linearPolynomial A j)=A.linear v j := by
  simp only [linearPolynomial,map_add,derivative_C,map_sum,derivative_mul,derivative_X,zero_mul,zero_add,eval_C]
  have h := congrArg (fun w => A.linear w j) (vector_sum v)
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using h

theorem derivative_substitute (A : Point k K→ᵃ[K] Point d K) (q v : Point k K) (f : Ambient d K) :
    derivative q v (substitute A f)=derivative (A q) (A.linear v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [substitute]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,derivative_mul,derivative_mul,hf,eval_substitute,eval_substitute,eval_X,derivative_X]
    rw [show substitute A (X j)=linearPolynomial A j by simp [substitute],derivative_linearPolynomial]

namespace Parameters
variable (M : Parameters K k d)

/-- These affine equations express that the point is fixed by projection
onto the flat. Their differentials detect every normal direction. -/
def equation (j : Fin d) : Ambient d K := X j-substitute M.retract (linearPolynomial M.param j)

theorem equation_mem (j : Fin d) : M.equation j∈M.ideal := by
  change substitute M.param (X j-substitute M.retract (linearPolynomial M.param j))=0
  rw [map_sub,sub_eq_zero]
  have eq := DFunLike.congr_fun (substitute_left_inverse _ _ M.left) (linearPolynomial M.param j)
  simpa only [substitute,aeval_X,AlgHom.comp_apply,AlgHom.id_apply] using eq.symm

theorem on_iff (p : Point d K) : M.variety.On p ↔ p∈Set.range M.param := by
  constructor
  · intro h
    refine ⟨M.retract p,?_⟩
    funext j
    have e := h (M.equation j) (M.equation_mem j)
    simp only [equation,map_sub,eval_X,eval_substitute,eval_linearPolynomial,sub_eq_zero] at e
    exact e.symm
  · rintro ⟨q,rfl⟩; exact M.on_param q

theorem tangent_eq (p : Point d K) (hp : M.variety.On p) :
    M.variety.tangent p=LinearMap.range M.param.linear := by
  apply le_antisymm
  · intro v hv
    refine ⟨M.retract.linear v,?_⟩
    funext j
    have e : derivative p v (M.equation j)=0 :=
      (derivative_apply ..).trans (hv (M.equation j) (M.equation_mem j))
    simp only [equation,map_sub,derivative_X,derivative_substitute,derivative_linearPolynomial,sub_eq_zero] at e
    exact e.symm
  · obtain ⟨q,rfl⟩ := (M.on_iff p).mp hp
    rintro _ ⟨w,rfl⟩ f hf
    change substitute M.param f=0 at hf
    rw [←derivative_apply,←derivative_substitute,hf,map_zero]

end Parameters
end
end TightJoints.SetTheory.Coordinate
