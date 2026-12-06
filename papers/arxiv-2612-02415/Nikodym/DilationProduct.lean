import Nikodym.DilationDimension

/-! The dimension of the closure agrees with the dimension of the punctured
family, whose coordinates are the scalar t and the point p+t u of V. -/
namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E] [Infinite E] {d : ℕ}

private abbrev SourceRing (V : Set (Fin d → E)) := GridPolynomial E d ⧸ vanishingIdeal V
private abbrev FamilyRing (V : Set (Fin d → E)) (p : Fin d → E) :=
  Polynomial (GridPolynomial E d) ⧸ dilationIdeal V p

private def baseToFamily (V : Set (Fin d → E)) (p : Fin d → E) : SourceRing V →ₐ[E] FamilyRing V p :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ E _).comp
    ({deformation p with commutes' := fun a => by simp [deformation]} :
      GridPolynomial E d →ₐ[E] Polynomial (GridPolynomial E d))) (by
        intro f hf
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply mem_dilationIdeal.mpr
        intro t _ u hu
        exact (eval_deformation p u f t).trans (mem_vanishingIdeal.mp hf _ hu))

private def productToFamily (V : Set (Fin d → E)) (p : Fin d → E) :
    Polynomial (SourceRing V) →ₐ[E] FamilyRing V p :=
  Polynomial.aevalTower (baseToFamily V p) (Ideal.Quotient.mk _ Polynomial.X)

omit [Infinite E] in
private theorem product_var (V : Set (Fin d → E)) (p : Fin d → E) :
    productToFamily V p Polynomial.X = Ideal.Quotient.mk _ Polynomial.X := by
  exact Polynomial.aevalTower_X _ _

omit [Infinite E] in
private theorem product_coeff (V : Set (Fin d → E)) (p : Fin d → E) (f : GridPolynomial E d) :
    productToFamily V p (Polynomial.C (Ideal.Quotient.mk _ f)) = Ideal.Quotient.mk _ (deformation p f) := by
  rw [productToFamily, Polynomial.aevalTower_C]
  rfl

private def evalAtSource (V : Set (Fin d → E)) (y : Fin d → E) (hy : y ∈ V) :
    SourceRing V →ₐ[E] E :=
  Ideal.Quotient.liftₐ _ (aeval y) (fun _ hf => mem_vanishingIdeal.mp hf _ hy)

private def evalAtFamily (V : Set (Fin d → E)) (p u : Fin d → E) (t : E) (ht : t ≠ 0)
    (hy : linePoint p u t ∈ V) : FamilyRing V p →ₐ[E] E :=
  Ideal.Quotient.liftₐ _ ({familyEval t u with commutes' := fun a => by simp [familyEval]} :
    Polynomial (GridPolynomial E d) →ₐ[E] E) (fun _ hf => mem_dilationIdeal.mp hf t ht u hy)

omit [Infinite E] in
private theorem eval_product (V : Set (Fin d → E)) (p u : Fin d → E) (t : E) (ht : t ≠ 0)
    (hy : linePoint p u t ∈ V) :
    (evalAtFamily V p u t ht hy).comp (productToFamily V p) =
      Polynomial.aevalTower (evalAtSource V (linePoint p u t) hy) t := by
  apply Polynomial.algHom_ext'
  · ext a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, Polynomial.aevalTower_C, product_coeff]
    exact eval_deformation p u f t
  · simp only [AlgHom.comp_apply, Polynomial.aevalTower_X, product_var]
    change familyEval t u Polynomial.X = t
    simp [familyEval]

theorem dilation_product_injective (V : Set (Fin d → E)) (p : Fin d → E) :
    Function.Injective (productToFamily V p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro F hf
  have hz (y : Fin d → E) (hy : y ∈ V) : F.map (evalAtSource V y hy).toRingHom = 0 := by
    apply polynomial_zero_off_origin
    intro t ht
    let u := fun i => (y i-p i)/t
    have eq : linePoint p u t = y := by
      funext i
      dsimp [linePoint,u]
      field_simp
      ring
    have h := AlgHom.congr_fun (eval_product V p u t ht (by rwa [eq])) F
    simp only [AlgHom.comp_apply] at h
    rw [hf, map_zero] at h
    change (F.map (evalAtSource V y hy).toRingHom).eval t = 0
    rw [Polynomial.eval_map]
    simpa [eq, Polynomial.aevalTower, Polynomial.eval₂AlgHom'] using h.symm
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (F.coeff n)
  rw [← hf]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_vanishingIdeal.mpr
  intro y hy
  have h := congrArg (fun g : Polynomial E => g.coeff n) (hz y hy)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h
  rw [← hf] at h
  exact h

omit [Infinite E] in
private theorem algebraic_product (V : Set (Fin d → E)) (p : Fin d → E)
    [(vanishingIdeal V).IsPrime] [(dilationIdeal V p).IsPrime] :
    letI := (productToFamily V p).toRingHom.toAlgebra
    Algebra.IsAlgebraic (Polynomial (SourceRing V)) (FamilyRing V p) := by
  let B := Polynomial (SourceRing V)
  let A := FamilyRing V p
  letI : Algebra B A := (productToFamily V p).toRingHom.toAlgebra
  let π := Ideal.Quotient.mk (dilationIdeal V p)
  let ι := Ideal.Quotient.mk (vanishingIdeal V)
  let φ := productToFamily V p
  have ax (i : Fin d) : IsAlgebraic B (π (Polynomial.C (X i))) := by
    apply IsAlgebraic.iff_exists_smul_integral.mpr
    refine ⟨Polynomial.X, Polynomial.X_ne_zero,?_⟩
    let b : B := Polynomial.C (ι (X i-C (p i)))
    have he : (Polynomial.X : B) • π (Polynomial.C (X i)) = φ b := by
      rw [Algebra.smul_def]
      change φ Polynomial.X * π (Polynomial.C (X i)) = φ (Polynomial.C (ι (X i - C (p i))))
      rw [show φ Polynomial.X = π Polynomial.X from product_var V p,
        show φ (Polynomial.C (ι (X i-C (p i)))) = π (deformation p (X i-C (p i))) from product_coeff V p _]
      rw [← map_mul]
      apply congrArg
      simp [deformation]
    rw [he]
    exact isIntegral_algebraMap (R := B) (A := A) (x := b)
  have acoeff (g : GridPolynomial E d) : IsAlgebraic B (π (Polynomial.C g)) := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      have h := isAlgebraic_algebraMap (R := B) (A := A) (Polynomial.C (ι (C a)))
      convert h using 1
      change π (Polynomial.C (C a)) = φ (Polynomial.C (ι (C a)))
      rw [show φ (Polynomial.C (ι (C a))) = π (deformation p (C a)) from product_coeff V p _]
      simp [deformation]
    | add a b ha hb => simpa only [map_add] using ha.add hb
    | mul_X f i hf => simpa only [map_mul] using hf.mul (ax i)
  constructor
  intro x
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective x
  change IsAlgebraic B (π F)
  induction F using Polynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | monomial n g =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have ht : (algebraMap B A) Polynomial.X = π Polynomial.X := product_var V p
    exact (acoeff g).mul ((ht ▸ isAlgebraic_algebraMap (R := B) (A := A) Polynomial.X).pow n)

theorem dilation_trdeg (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V)
    [(vanishingIdeal V).IsPrime] :
    Algebra.trdeg E (Polynomial (GridPolynomial E d) ⧸ dilationIdeal V p) =
      Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) + 1 := by
  let B := Polynomial (SourceRing V)
  let A := FamilyRing V p
  haveI := dilationIdeal_isPrime V p hp
  letI : Algebra B A := (productToFamily V p).toRingHom.toAlgebra
  haveI : IsScalarTower E B A := .of_algebraMap_eq fun x => ((productToFamily V p).commutes x).symm
  haveI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr (dilation_product_injective V p)
  haveI : Algebra.IsAlgebraic B A := algebraic_product V p
  change Algebra.trdeg E A = _
  rw [← trdeg_add_eq E B (A := A), show Algebra.trdeg B A = 0 from trdeg_eq_zero, add_zero]
  change Algebra.trdeg E (Polynomial (SourceRing V)) = _
  rw [← trdeg_add_eq E (SourceRing V) (A := Polynomial (SourceRing V)), Polynomial.trdeg_of_isDomain]

end
end Nikodym
