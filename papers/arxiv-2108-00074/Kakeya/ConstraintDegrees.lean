import Kakeya.PointRank

namespace Kakeya
open MvPolynomial
noncomputable section
variable {F σ : Type*} [Field F]

theorem lineRestriction_at_origin (p v : σ → F) (f : Poly σ F) :
    lineRestriction p v f = lineRestriction 0 v (shift p f) := by
  have eq : lineRestriction p v = (lineRestriction 0 v).comp (shift p).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lineRestriction,shift]
    · intro i
      simp [lineRestriction,shift]
  exact DFunLike.congr_fun eq f

private theorem origin_monomial [Fintype σ] (v : σ → F) (m : σ →₀ ℕ) (c : F) :
    lineRestriction 0 v (monomial m c) = Polynomial.C (eval v (monomial m c)) * Polynomial.X^m.degree := by
  simp only [lineRestriction,eval₂Hom_monomial,eval_monomial,Pi.zero_apply,map_zero,zero_add,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),mul_pow,map_mul,map_prod,map_pow,Finsupp.degree_eq_sum]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp),Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

theorem origin_coefficient [Fintype σ] (v : σ → F) (f : Poly σ F) (j : ℕ) :
    (lineRestriction 0 v f).coeff j = eval v (homogeneousComponent j f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [map_add,Polynomial.coeff_add,hf,hg]
  | monomial m c =>
    rw [origin_monomial,homogeneousComponent_of_mem (isHomogeneous_monomial c (n:=m.degree) rfl)]
    by_cases h : m.degree = j
    · subst j
      simp
    · simp [Polynomial.coeff_X_pow,Ne.symm h]

/-- The jth coefficient after taking the ith horizontal derivative uses only
the homogeneous part of degree |i|+j in the Taylor expansion at p. -/
theorem lineCoefficient_component {n : ℕ} (p : Fin (n+1) → F) (b : Fin n → F)
    (i : Exponent n) (j : ℕ) (f : Poly (Fin (n+1)) F) :
    lineCoefficient p b i j f =
      eval (Fin.cons 1 b) (hasse (i.cons 0) (homogeneousComponent (i.degree+j) (shift p f))) := by
  rw [lineCoefficient_apply,lineRestriction_at_origin,← shift_hasse,origin_coefficient,
    ← hasse_homogeneousComponent,degree_cons,zero_add,add_comm j]

/-- Every individual line condition has rank one. -/
theorem lineCoefficient_surjective {n : ℕ} (p : Fin (n+1) → F) (b : Fin n → F)
    (i : Exponent n) (j : ℕ) : Function.Surjective (lineCoefficient p b i j) := by
  intro c
  let m : Exponent (n+1) := i.cons j
  let f := (shift p).symm (monomial m c)
  refine ⟨f,?_⟩
  rw [lineCoefficient_component]
  change eval _ (hasse _ (homogeneousComponent _ (shift p ((shift p).symm _)))) = c
  rw [AlgEquiv.apply_symm_apply,homogeneousComponent_of_mem (isHomogeneous_monomial c (n:=m.degree) rfl)]
  have deg : m.degree=i.degree+j := by simp [m,degree_cons,add_comm]
  rw [if_pos deg.symm,hasse_monomial_index]
  have exp : m-i.cons 0 = Finsupp.single 0 j := by
    ext k
    refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp [m,Finsupp.tsub_apply]
  have prod : (∏ k, ((m k).choose ((i.cons 0) k):F))=1 := by
    rw [Fin.prod_univ_succ]
    simp [m]
  rw [exp,prod,mul_one,eval_monomial,Finsupp.prod_single_index]
  · simp
  · exact pow_zero _

theorem lineCoefficient_codimension {n : ℕ} (p : Fin (n+1) → F) (b : Fin n → F)
    (i : Exponent n) (j : ℕ) :
    Module.finrank F (Poly (Fin (n+1)) F ⧸ (lineCoefficient p b i j).ker) = 1 := by
  rw [((lineCoefficient p b i j).quotKerEquivOfSurjective (lineCoefficient_surjective p b i j)).finrank_eq,Module.finrank_self]

end
end Kakeya
