import Nikodym.JetInterpolation
import Mathlib.Algebra.CharP.Algebra

/-! The Frobenius-power selector in the corrected proof of Lemma 2.6. -/

namespace Nikodym
noncomputable section
open scoped Classical
open MvPolynomial
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {d : ℕ}

theorem grid_frobenius_sub (x y : GridPolynomial E d) (e : ℕ) :
    (x-y)^(Fintype.card K ^ e) = x^(Fintype.card K ^ e) - y^(Fintype.card K ^ e) := by
  obtain ⟨k, hp, hq⟩ := FiniteField.card K (ringChar K)
  letI : Fact (ringChar K).Prime := ⟨hp⟩
  letI : CharP E (ringChar K) := charP_of_injective_algebraMap (algebraMap K E).injective _
  letI : CharP (GridPolynomial E d) (ringChar K) :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (Fin d) E) _
  rw [hq, ← pow_mul]
  exact sub_pow_char_pow ..

theorem grid_frobenius_factor (a : Fin d → K) (i : Fin d) (e : ℕ) :
    ((1 - (X i - C (algebraMap K E (a i))) ^ (Fintype.card K - 1)) : GridPolynomial E d)^(Fintype.card K ^ e) =
      1 - (X i - C (algebraMap K E (a i))) ^ ((Fintype.card K - 1) * Fintype.card K ^ e) := by
  rw [grid_frobenius_sub (K := K), one_pow, pow_mul]

def frobeniusSelector (E : Type*) [Field E] [Algebra K E] (a : Fin d → K) (e : ℕ) : GridPolynomial E d :=
  ∏ i, ((1 - (X i - C (algebraMap K E (a i)))^(Fintype.card K - 1)) : GridPolynomial E d)^(Fintype.card K ^ e)

theorem frobeniusSelector_at (a b : Fin d → K) (n e : ℕ) (hN : n ≤ Fintype.card K ^ e) :
    Ideal.Quotient.mk (pointIdeal E b ^ n) (frobeniusSelector E a e) = if b = a then 1 else 0 := by
  rw [frobeniusSelector, Finset.prod_pow]
  change Ideal.Quotient.mk _ (gridSelector E a ^ _) = _
  by_cases he : b = a
  · subst b
    have hres : 1 - gridSelector E a ∈ pointIdeal E a := by
      change eval _ _ = 0
      simp [gridSelector_eval]
    have hpow := Ideal.pow_le_pow_right hN (Ideal.pow_mem_pow hres _)
    have hs := grid_frobenius_sub (K := K) (1 : GridPolynomial E d) (1-gridSelector E a) e
    simp only [sub_sub_cancel, one_pow] at hs
    rw [hs, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hpow, sub_zero, if_pos rfl]
  · have hres : gridSelector E a ∈ pointIdeal E b := by
      change eval _ _ = 0
      simp [gridSelector_eval, he]
    rw [if_neg he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right hN (Ideal.pow_mem_pow hres _))

/-- Multiplying arbitrary representatives by the corrected selectors interpolates them all. -/
theorem interpolate_with_frobenius (a : (Fin d → K) → GridPolynomial E d) (n e : ℕ)
    (hN : n ≤ Fintype.card K ^ e) (t : Fin d → K) :
    Ideal.Quotient.mk (pointIdeal E t ^ n) (∑ p, frobeniusSelector E p e * a p) =
      Ideal.Quotient.mk (pointIdeal E t ^ n) (a t) := by
  simp [map_sum, frobeniusSelector_at _ _ _ _ hN, ite_mul]

theorem unrestricted_jet_interpolation_frobenius (n : ℕ) (a : ∀ p : Fin d → K,
    GridPolynomial E d ⧸ (pointIdeal E p ^ n)) :
    ∃ g : (Fin d → K) → GridPolynomial E d, ∀ t : Fin d → K,
      Ideal.Quotient.mk (pointIdeal E t ^ n) (∑ p, frobeniusSelector E p n * g p) = a t := by
  choose g hg using fun p => Ideal.Quotient.mk_surjective (a p)
  have hn : n ≤ Fintype.card K ^ n :=
    (show n < 2^n from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) _)
  exact ⟨g, fun t => (interpolate_with_frobenius g n n hn t).trans (hg t)⟩

end
end Nikodym
