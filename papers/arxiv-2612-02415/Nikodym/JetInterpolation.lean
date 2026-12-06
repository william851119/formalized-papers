import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-! Local interpolation on the finite-field grid in §2.4 of arXiv:2612.02415v1. -/

namespace Nikodym

noncomputable section
open scoped Classical
open MvPolynomial

abbrev GridPolynomial (E : Type*) [CommSemiring E] (d : ℕ) := MvPolynomial (Fin d) E

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {d : ℕ}

/-- The maximal ideal at a grid point, in polynomials over the coefficient extension. -/
def pointIdeal (E : Type*) [Field E] [Algebra K E] (p : Fin d → K) :
    Ideal (GridPolynomial E d) :=
  RingHom.ker (eval fun i => algebraMap K E (p i))

def gridSelector (E : Type*) [Field E] [Algebra K E] (p : Fin d → K) :
    GridPolynomial E d :=
  ∏ i, (1 - (X i - C (algebraMap K E (p i))) ^ (Fintype.card K - 1))

theorem gridSelector_eval (p t : Fin d → K) :
    eval (fun i => algebraMap K E (t i)) (gridSelector E p) = if t = p then 1 else 0 := by
  classical
  have hq : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K); omega
  by_cases h : t = p
  · subst t
    simp [gridSelector, hq]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hp := congrArg (algebraMap K E) (FiniteField.pow_card_sub_one_eq_one (t i - p i) (sub_ne_zero.mpr hi))
    simp only [map_pow, map_sub, map_one] at hp
    simp only [gridSelector, map_prod, map_sub, map_one, map_pow, eval_X, eval_C, if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hp, sub_self]

/-- A polynomial congruent to one at a point is a unit in every jet algebra there. -/
theorem isUnit_jet_of_residue_one {R : Type*} [CommRing R] (I : Ideal R) {f : R}
    (hf : 1 - f ∈ I) (n : ℕ) : IsUnit (Ideal.Quotient.mk (I ^ n) f) := by
  let π := Ideal.Quotient.mk (I ^ n)
  have hnil : IsNilpotent (1 - π f) := by
    refine ⟨n, ?_⟩
    change (1 - Ideal.Quotient.mk (I ^ n) f) ^ n = 0
    rw [← map_one (Ideal.Quotient.mk (I ^ n)), ← map_sub, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hf n
  simpa [π] using hnil.isUnit_one_sub

theorem printedSelector_unit_at (p : Fin d → K) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (pointIdeal E p ^ n) (gridSelector E p ^ n)) := by
  apply isUnit_jet_of_residue_one
  change eval _ _ = 0
  simp [gridSelector_eval]

theorem printedSelector_zero_off_diagonal (p t : Fin d → K) (h : t ≠ p) (n : ℕ) :
    Ideal.Quotient.mk (pointIdeal E t ^ n) (gridSelector E p ^ n) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.pow_mem_pow
  change eval _ _ = 0
  simp [gridSelector_eval, h]

/-- The original nth power can be converted into an actual coordinate idempotent. -/
def jetSelector (E : Type*) [Field E] [Algebra K E] (p : Fin d → K) (n : ℕ) :=
  1 - (1 - gridSelector E p ^ n) ^ n

theorem jetSelector_at (p t : Fin d → K) (n : ℕ) :
    Ideal.Quotient.mk (pointIdeal E t ^ n) (jetSelector E p n) =
      if t = p then 1 else 0 := by
  classical
  by_cases h : t = p
  · subst t
    have hp : 1 - gridSelector E p ^ n ∈ pointIdeal E p := by
      change eval _ _ = 0
      simp [gridSelector_eval]
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp n)
    rw [if_pos rfl, jetSelector, map_sub, map_one, hz, sub_zero]
  · have hp : gridSelector E p ∈ pointIdeal E t := by
      change eval _ _ = 0
      simp [gridSelector_eval, h]
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp n)
    simp only [jetSelector, map_sub, map_one, map_pow] at hz ⊢
    simp [hz, h]

theorem unrestricted_jet_interpolation (n : ℕ) (a : ∀ p : Fin d → K,
    GridPolynomial E d ⧸ (pointIdeal E p ^ n)) :
    ∃ f : GridPolynomial E d, ∀ p, Ideal.Quotient.mk (pointIdeal E p ^ n) f = a p := by
  classical
  choose f hf using fun p => Ideal.Quotient.mk_surjective (a p)
  refine ⟨∑ p, jetSelector E p n * f p, fun t => ?_⟩
  simp only [map_sum, map_mul, jetSelector_at]
  simp [ite_mul, hf]

/-- Over characteristic two the printed selector at zero fails already in the third jet.
The computation works in every coefficient field where three is nonzero. -/
theorem cubic_selector_not_one {L : Type*} [Field L] (h3 : (3 : L) ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial L)} ^ 3)
      ((1 - Polynomial.X) ^ 3) ≠ 1 := by
  intro he
  have hm : (1 - Polynomial.X : Polynomial L) ^ 3 - 1 ∈
      Ideal.span {(Polynomial.X : Polynomial L)} ^ 3 :=
    Ideal.Quotient.eq.mp (he.trans (map_one _).symm)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hm
  have h := hm 1 (by decide)
  have heq : (1 - Polynomial.X : Polynomial L) ^ 3 - 1 =
      Polynomial.C (-3) * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by
    simp only [map_neg, map_ofNat]
    ring
  rw [heq] at h
  exact h3 (by simpa [Polynomial.coeff_X_pow] using h)

end

end Nikodym
