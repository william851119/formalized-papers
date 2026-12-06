import Nikodym.RadicalBasis
import Nikodym.RadicalIndependence
import Nikodym.OrderLower
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Nikodym

open scoped BigOperators

noncomputable def signNumbering (n : ℕ) : Fin (2^n) ≃ Signs n :=
  (Fintype.equivFinOfCardEq (card_signs n)).symm

noncomputable def radicalEmbeddings (p : ℕ → ℕ) (n : ℕ) (i : Fin (2^n)) :
    radicalOrder p n →+* ℝ := realEval p n (signNumbering n i)

theorem integral_radical_trace (p : ℕ → ℕ) (n : ℕ) (x : radicalOrder p n) :
    (towerTrace p n x : ℝ) = traceEval (radicalEmbeddings p n) x := by
  rw [← sum_realEval,traceEval]
  exact ((signNumbering n).sum_comp (fun s ↦ realEval p n s x)).symm

theorem positive_radical_square (p : ℕ → ℕ) (n : ℕ) (h : IndependentRadicands p n)
    (x : radicalOrder p n) (hx : x ≠ 0) : 1 ≤ traceEval (radicalEmbeddings p n) (x^2) := by
  have nonzero (i : Fin (2^n)) : radicalEmbeddings p n i x ≠ 0 := by
    intro H
    exact hx (realEval_injective _ _ h (signNumbering n i) (H.trans (map_zero _).symm))
  have pos : 0 < traceEval (radicalEmbeddings p n) (x^2) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro s _
    rw [map_pow]
    exact sq_pos_of_ne_zero (nonzero s)
  rw [← integral_radical_trace] at pos ⊢
  have integer : 0 < towerTrace p n (x^2) := by exact_mod_cast pos
  exact_mod_cast (show (1:ℤ) ≤ towerTrace p n (x^2) by omega)

/-- A vanishing reduction and uniformly small conjugates force an integral norm
divisible by q whose absolute value is strictly less than q. -/
theorem radical_norm_lift (p : ℕ → ℕ) (n : ℕ) (h : IndependentRadicands p n)
    (q : ℕ) (u : ℕ → ZMod q) (roots : ∀ i, u i^2 = p i)
    (x : radicalOrder p n) (hx : radicalReduction p u roots n x = 0)
    (small : ∀ s, |radicalEmbeddings p n s x| < (q:ℝ)^(1/((2^n : ℕ):ℝ))) : x = 0 := by
  by_contra nx
  have positive (i : Fin (2^n)) : 0 < |radicalEmbeddings p n i x| := by
    apply abs_pos.mpr
    intro H
    exact nx (realEval_injective _ _ h (signNumbering n i) (H.trans (map_zero _).symm))
  have prod : ∏ i, radicalEmbeddings p n i x = (towerNorm p n x : ℝ) :=
    ((signNumbering n).prod_comp (fun s ↦ realEval p n s x)).trans (prod_realEval p n x)
  have norm : (∏ i, |radicalEmbeddings p n i x|) = |(towerNorm p n x : ℝ)| := by
    rw [← prod, Finset.abs_prod]
  have ne : towerNorm p n x ≠ 0 := by
    intro H
    have pos := Finset.prod_pos (s := Finset.univ) (fun i _ ↦ positive i)
    simp [norm,H] at pos
  have lt : |(towerNorm p n x : ℝ)| < q := by
    rw [← norm]
    calc
      _ < ∏ _i : Fin (2^n), (q:ℝ)^(1/((2^n : ℕ):ℝ)) :=
        Finset.prod_lt_prod_of_nonempty (fun i _ ↦ positive i) (fun i _ ↦ small i) Finset.univ_nonempty
      _ = q := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
  have integer : |towerNorm p n x| < (q:ℤ) := by exact_mod_cast lt
  have dvd := radicalReduction_dvd_norm p q u roots n x hx
  apply ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd ?_)
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
  simpa only [abs_of_nonneg (Int.natCast_nonneg q)] using integer

end Nikodym
