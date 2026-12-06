import Nikodym.ParameterKernel
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.FiniteType

/-! The dilation family and its special fiber in the proof of Lemma 2.7. -/

namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E] {d r : ℕ}

def familyEval (t : E) (v : Fin d → E) : Polynomial (GridPolynomial E d) →+* E :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval v))

/-- The zero fiber of the common zero locus of the polynomials vanishing on the
nonzero-parameter dilation family through p. -/
def tangentCone (V : Set (Fin d → E)) (p : Fin d → E) : Set (Fin d → E) :=
  {v | ∀ F : Polynomial (GridPolynomial E d),
    (∀ t : E, t ≠ 0 → ∀ u, linePoint p u t ∈ V → familyEval t u F = 0) →
    familyEval 0 v F = 0}

def deformation (p : Fin d → E) : GridPolynomial E d →+* Polynomial (GridPolynomial E d) :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (C (p i)) + Polynomial.X * Polynomial.C (X i))

theorem eval_deformation (p v : Fin d → E) (f : GridPolynomial E d) (t : E) :
    familyEval t v (deformation p f) = eval (linePoint p v t) f := by
  have h : (familyEval t v).comp (deformation p) = eval (linePoint p v t) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [deformation, familyEval]
    · intro i
      simp [deformation, familyEval, linePoint]
      exact mul_comm _ _
  exact RingHom.congr_fun h f

theorem constant_deformation (p : Fin d → E) (f : GridPolynomial E d) :
    (deformation p f).coeff 0 = C (eval p f) := by
  have h : Polynomial.constantCoeff.comp (deformation p) = C.comp (eval p) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [deformation]
  exact RingHom.congr_fun h f

theorem jet_dvd_deformation (p : Fin d → E) (n : ℕ) {f : GridPolynomial E d}
    (hf : f ∈ RingHom.ker (eval p) ^ n) : Polynomial.X ^ n ∣ deformation p f := by
  let J : Ideal (Polynomial (GridPolynomial E d)) := Ideal.span {Polynomial.X}
  have h : RingHom.ker (eval p) ≤ J.comap (deformation p) := by
    intro g hg
    change deformation p g ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, constant_deformation]
    change eval p g = 0 at hg
    simp [hg]
  have hm := ((pow_le_pow_left' h n).trans (Ideal.le_comap_pow (deformation p) n)) hf
  simpa only [Ideal.mem_comap, J, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hm

def centeredCoordinates (p : Fin d → E) (j : Fin r → Fin d) :
    GridPolynomial E r →ₐ[E] GridPolynomial E d :=
  aeval fun i => X (j i) - C (p (j i))

def scaleVariables : GridPolynomial E r →+* Polynomial (GridPolynomial E r) :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.X * Polynomial.C (X i))

theorem deformation_centered (p : Fin d → E) (j : Fin r → Fin d) (f : GridPolynomial E r) :
    deformation p (centeredCoordinates p j f) =
      (scaleVariables f).map (rename j).toRingHom := by
  have h : (deformation p).comp (centeredCoordinates p j).toRingHom =
      (Polynomial.mapRingHom (rename j).toRingHom).comp scaleVariables := by
    apply MvPolynomial.ringHom_ext <;> intro i <;>
      simp [centeredCoordinates, deformation, scaleVariables]
  exact RingHom.congr_fun h f

theorem eval_one_scale (f : GridPolynomial E r) : (scaleVariables f).eval 1 = f := by
  have h : (Polynomial.evalRingHom 1).comp scaleVariables = RingHom.id (GridPolynomial E r) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [scaleVariables]
  exact RingHom.congr_fun h f

theorem degree_scale_le (f : GridPolynomial E r) : (scaleVariables f).natDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
  apply (Polynomial.natDegree_mul_le ..).trans
  simp only [scaleVariables, eval₂Hom_C, RingHom.comp_apply, Polynomial.natDegree_C, Nat.zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans (b := ∑ i, m i)
  · apply Finset.sum_le_sum
    intro i _
    simp only [map_pow, eval₂Hom_X']
    apply (Polynomial.natDegree_pow_le ..).trans
    simp
  · simpa only [← Finsupp.sum_fintype m (fun _ s => s) (fun _ => rfl)] using le_totalDegree hm

/-- Every class in the jet algebra satisfies a monic equation of degree n. -/
theorem finite_local_jet (I : Ideal (GridPolynomial E d)) (p : Fin d → E) (n : ℕ) :
    Module.Finite E (GridPolynomial E d ⧸ localJetIdeal I p n) := by
  let J := localJetIdeal I p n
  haveI : Algebra.IsIntegral E (GridPolynomial E d ⧸ J) := by
    constructor
    intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    let a := eval p f
    have hh : f - C a ∈ RingHom.ker (eval p) := by simp [RingHom.mem_ker, a]
    have hj : (f - C a)^n ∈ J := Ideal.mem_sup_left (Ideal.pow_mem_pow hh n)
    refine ⟨(Polynomial.X - Polynomial.C a)^n, (Polynomial.monic_X_sub_C a).pow n, ?_⟩
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change ((Ideal.Quotient.mk J) f - (Ideal.Quotient.mk J) (C a))^n = 0
    rw [← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hj
  exact Algebra.IsIntegral.finite

end
end Nikodym
