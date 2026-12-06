import Nikodym.JetInterpolation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Derivative

/-! A counterexample to the value of the printed selector on its diagonal jet. -/

namespace Nikodym
open MvPolynomial

def printedSelectorClaim (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] : Prop :=
  ∀ (d n : ℕ), 2 ≤ d → 0 < n → ∀ p : Fin d → K,
    Ideal.Quotient.mk (pointIdeal E p ^ n) (gridSelector E p ^ n) = 1

/-- The first potentially nonconstant coefficient in the restriction to a coordinate axis. -/
theorem selector_axis_coefficient (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] :
    (((1 - Polynomial.X ^ (Fintype.card K - 1) : Polynomial E) ^ (Fintype.card K + 1) - 1).coeff
      (Fintype.card K - 1)) = -1 := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have castq : (q : E) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K E) (Nat.cast_card_eq_zero K)
  let g := (1 - Polynomial.X : Polynomial E)^(q+1) - 1
  have he := Polynomial.coeff_expand_mul (show 0 < q-1 by omega) g 1
  have deriv := Polynomial.coeff_derivative g 0
  have h1 : g.coeff 1 = -1 := calc
    g.coeff 1 = g.derivative.coeff 0 := by simpa using deriv.symm
    _ = -1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [g, Polynomial.derivative_pow_succ, castq]
  simpa [g, q, Polynomial.expand_X] using he.trans h1

/-- In every finite field the selector fails on the plane at the origin, at order q+1. -/
theorem selector_not_one_at_order_card_succ (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] :
    Ideal.Quotient.mk (pointIdeal E (0 : Fin 2 → K) ^ (Fintype.card K + 1))
      (gridSelector E (0 : Fin 2 → K) ^ (Fintype.card K + 1)) ≠ 1 := by
  intro hd'
  let p : Fin 2 → K := 0
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  let φ : GridPolynomial E 2 →+* Polynomial E :=
    eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)
  let J : Ideal (Polynomial E) := Ideal.span {Polynomial.X}
  have hφ : pointIdeal E p ≤ J.comap φ := by
    intro f hf
    change φ f ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have heval : (Polynomial.evalRingHom 0).comp φ = eval (fun i => algebraMap K E (p i)) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [φ]
      · intro i
        by_cases hi : i = 0 <;> simp [φ, p, hi]
    exact (RingHom.congr_fun heval f).trans hf
  have hpow : pointIdeal E p ^ (q+1) ≤ (J ^ (q+1)).comap φ :=
    (pow_le_pow_left' hφ _).trans (Ideal.le_comap_pow φ _)
  have hd : gridSelector E p ^ (q+1) - 1 ∈ pointIdeal E p ^ (q+1) :=
    Ideal.Quotient.eq.mp (hd'.trans (map_one _).symm)
  have hs : φ (gridSelector E p) = 1 - Polynomial.X ^ (q-1) := by
    have pos : Fintype.card K - 1 ≠ 0 := by change q - 1 ≠ 0; omega
    simp [φ, gridSelector, p, Fin.prod_univ_two, pos, q]
  have hm : (1 - Polynomial.X ^ (q-1) : Polynomial E) ^ (q+1) - 1 ∈ J ^ (q+1) := by
    simpa only [Ideal.mem_comap, map_sub, map_pow, map_one, hs] using hpow hd
  dsimp only [J] at hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hm
  have hz := hm (q-1) (by omega)
  rw [selector_axis_coefficient K E] at hz
  exact one_ne_zero (neg_eq_zero.mp hz)

theorem refute_printedSelectorClaim_all_fields (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] :
    ¬ printedSelectorClaim K E := fun h => selector_not_one_at_order_card_succ K E
      (h 2 _ (by decide) (Nat.succ_pos _) 0)

theorem refute_printedSelectorClaim (E : Type*) [Field E] [Algebra (ZMod 2) E] [CharP E 2] :
    ¬ printedSelectorClaim (ZMod 2) E := refute_printedSelectorClaim_all_fields _ _

def printedSelectorClaimF2 : Prop :=
  printedSelectorClaim (ZMod 2) (AlgebraicClosure (ZMod 2))

theorem refute_printedSelectorClaimF2 : ¬ printedSelectorClaimF2 :=
  refute_printedSelectorClaim _

end Nikodym
