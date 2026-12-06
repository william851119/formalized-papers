import Nikodym.PrincipalSection
import Nikodym.DilationDimension
import Nikodym.TangentComponent

/-! The principal section of the punctured dilation family supplies the full
local Hilbert–Samuel lower bound, including singular points of V. -/
namespace Nikodym
noncomputable section
open MvPolynomial
variable {E : Type*} [Field E] [IsAlgClosed E] {d r : ℕ}

theorem exists_tangent_component (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V)
    [(vanishingIdeal V).IsPrime]
    (dim : (r : Cardinal) ≤ Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V)) :
    ∃ P : Ideal (GridPolynomial E d), P.IsPrime ∧ vanishingIdeal (tangentCone V p) ≤ P ∧
      (r : Cardinal) ≤ Algebra.trdeg E (GridPolynomial E d ⧸ P) := by
  let R := GridPolynomial E d
  let J := dilationIdeal V p
  let A := Polynomial R ⧸ J
  haveI : J.IsPrime := dilationIdeal_isPrime V p hp
  haveI : Algebra.FiniteType E (Polynomial R) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let z0 : Polynomial R →ₐ[E] E :=
    { familyEval 0 0 with
      commutes' := fun a => by
        change familyEval (0:E) (0 : Fin d → E) (Polynomial.C (C a)) = a
        simp [familyEval] }
  let z := Ideal.Quotient.liftₐ J z0 (fun _ hf => dilation_origin V p hp hf)
  let t := Ideal.Quotient.mk J Polynomial.X
  have ht : z t = 0 := by change familyEval 0 0 Polynomial.X = 0; simp [familyEval]
  obtain ⟨Q,hQ,tQ,htr⟩ := principal_section_component z t ht (dilation_trdeg_lower V p dim)
  let π := (Ideal.Quotient.mkₐ E Q).comp (Ideal.Quotient.mkₐ E J)
  let φ : R →ₐ[E] (A ⧸ Q) := π.comp Polynomial.CAlgHom
  have hπ (F : Polynomial R) : π F = φ (F.coeff 0) := by
    have drop : Polynomial.X ∣ F - Polynomial.C (F.coeff 0) := by
      rw [Polynomial.X_dvd_iff]
      simp
    obtain ⟨B,hB⟩ := drop
    have eq := congrArg π hB
    have h0 : π Polynomial.X = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr tQ
    rw [map_sub, map_mul, h0, zero_mul, sub_eq_zero] at eq
    exact eq
  have surj : Function.Surjective φ := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨F.coeff 0,(hπ F).symm⟩
  let P := RingHom.ker φ
  haveI : P.IsPrime := RingHom.ker_isPrime _
  refine ⟨P,inferInstance,?_,?_⟩
  · have null : vanishingIdeal (affineZeroLocus P) = P := by
      have compat : vanishingIdeal (affineZeroLocus P) =
          MvPolynomial.vanishingIdeal E (MvPolynomial.zeroLocus E P) := by
        ext f
        exact mem_vanishingIdeal
      rw [compat, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    intro f hf
    rw [← null]
    apply mem_vanishingIdeal.mpr
    intro v hv
    apply mem_vanishingIdeal.mp hf v
    intro F hF
    have inJ := mem_dilationIdeal.mpr hF
    have inP : F.coeff 0 ∈ P := by
      change φ (F.coeff 0) = 0
      rw [← hπ]
      change Ideal.Quotient.mk Q (Ideal.Quotient.mk J F) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr inJ, map_zero]
    have hz := hv _ inP
    change (F.map (eval v)).eval 0 = 0
    rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  · let e := Ideal.quotientKerAlgEquivOfSurjective (f := φ) surj
    exact htr.trans_eq e.trdeg_eq.symm

theorem local_hilbert_lower (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V)
    [(vanishingIdeal V).IsPrime]
    (dim : (r : Cardinal) ≤ Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V))
    (n : ℕ) (hn : 0<n) :
    (n+r-1).choose r ≤ hilbertSamuelNat (vanishingIdeal V) p n := by
  obtain ⟨P,hP,inc,htr⟩ := exists_tangent_component V p hp dim
  exact hilbert_samuel_from_tangent_component V p P inc htr n hn

end
end Nikodym
