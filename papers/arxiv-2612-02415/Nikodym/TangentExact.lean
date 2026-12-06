import Nikodym.TangentLower
import Nikodym.DilationProduct
import Nikodym.SectionDimension

/-! The upper dimension of the tangent cone. Together with
`exists_tangent_component`, a prime of dimension exactly r is attained. -/
namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E] [IsAlgClosed E] {d r : ℕ}

theorem tangent_prime_dimension_le (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V)
    [(vanishingIdeal V).IsPrime]
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = r)
    (P : Ideal (GridPolynomial E d)) [P.IsPrime] (inc : vanishingIdeal (tangentCone V p) ≤ P) :
    Algebra.trdeg E (GridPolynomial E d ⧸ P) ≤ r := by
  let R := GridPolynomial E d
  let J := dilationIdeal V p
  let A := Polynomial R ⧸ J
  haveI : J.IsPrime := dilationIdeal_isPrime V p hp
  haveI : Algebra.FiniteType E (Polynomial R) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let ev := Polynomial.aevalTower (Ideal.Quotient.mkₐ E P) 0
  have zeroCoeff (F : Polynomial R) : ev F = Ideal.Quotient.mk P (F.coeff 0) := by
    have cut : Polynomial.X ∣ F - Polynomial.C (F.coeff 0) := by rw [Polynomial.X_dvd_iff]; simp
    obtain ⟨B,hB⟩ := cut
    have he := congrArg ev hB
    have h0 : ev Polynomial.X = 0 := Polynomial.aevalTower_X _ _
    rw [map_sub, map_mul, h0, zero_mul, sub_eq_zero] at he
    have e : ev F = ev (Polynomial.C (F.coeff 0)) := he
    exact e.trans (Polynomial.aevalTower_C _ _ _)
  have kill (F : Polynomial R) (hf : F ∈ J) : ev F = 0 := by
    rw [zeroCoeff, Ideal.Quotient.eq_zero_iff_mem]
    apply inc
    apply mem_vanishingIdeal.mpr
    intro v hv
    have he := hv F (mem_dilationIdeal.mp hf)
    change (F.map (eval v)).eval 0 = 0 at he
    rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at he
  let φ : A →ₐ[E] (R ⧸ P) := Ideal.Quotient.liftₐ J ev kill
  have surj : Function.Surjective φ := by
    intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk J (Polynomial.C f),?_⟩
    exact Polynomial.aevalTower_C _ _ _
  let Q : Ideal A := RingHom.ker φ
  haveI : Q.IsPrime := RingHom.ker_isPrime _
  have ne : Q ≠ ⊥ := by
    intro eq
    have hmem : Ideal.Quotient.mk J Polynomial.X ∈ Q := Polynomial.aevalTower_X _ _
    have hz : Ideal.Quotient.mk J Polynomial.X = 0 := Ideal.mem_bot.mp (eq ▸ hmem)
    have h := mem_dilationIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz) 1 one_ne_zero 0
      (by rwa [show linePoint p 0 1 = p by funext i; simp [linePoint]])
    simp [familyEval] at h
  have lower := trdeg_nonzero_quotient_lt (E := E) (A := A) Q ne
  let e : (A ⧸ Q) ≃ₐ[E] (R ⧸ P) := Ideal.quotientKerAlgEquivOfSurjective (f := φ) surj
  have tr : Algebra.trdeg E (A ⧸ Q) = Algebra.trdeg E (R ⧸ P) := e.trdeg_eq
  rw [tr] at lower
  change _ < Algebra.trdeg E (Polynomial (GridPolynomial E d) ⧸ dilationIdeal V p) at lower
  rw [dilation_trdeg V p hp, dim, ← Cardinal.succ_natCast, Order.lt_succ_iff] at lower
  exact lower

theorem tangent_cone_dimension (V : Set (Fin d → E)) (p : Fin d → E) (hp : p ∈ V)
    [(vanishingIdeal V).IsPrime]
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = r) :
    (∃ P : Ideal (GridPolynomial E d), P.IsPrime ∧ vanishingIdeal (tangentCone V p) ≤ P ∧
      Algebra.trdeg E (GridPolynomial E d ⧸ P) = r) ∧
    (∀ (P : Ideal (GridPolynomial E d)) [P.IsPrime], vanishingIdeal (tangentCone V p) ≤ P →
      Algebra.trdeg E (GridPolynomial E d ⧸ P) ≤ r) := by
  obtain ⟨P,hP,inc,hr⟩ := exists_tangent_component V p hp dim.ge
  exact ⟨⟨P,hP,inc,(tangent_prime_dimension_le V p hp dim P inc).antisymm hr⟩,
    tangent_prime_dimension_le V p hp dim⟩

end
end Nikodym
