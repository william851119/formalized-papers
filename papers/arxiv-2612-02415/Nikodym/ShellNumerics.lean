import Nikodym.Dyadic
import Nikodym.Extremal

/-! Numerical estimates for the fixed-order constructions, including the transition from
the lattice radius to the size of the finite field. -/

open scoped BigOperators
namespace Nikodym

theorem coeffBox_volume_lower {ι R : Type*} [Fintype ι] [AddCommGroup R] (B : Module.Basis ι ℤ R)
    (T : ℝ) (hT : 0 ≤ T) : T^(Fintype.card ι) ≤ ((coeffBox B T).ncard:ℝ) := by
  rw [card_coeffBox B T hT]
  push_cast
  apply pow_le_pow_left₀ hT
  linarith [Nat.lt_floor_add_one T, Nat.cast_nonneg (α:=ℝ) ⌊T⌋₊]

theorem digit_volume_lower {ι R : Type*} [Fintype ι] [AddCommGroup R] (B : Module.Basis ι ℤ R)
    (k : ℕ) (T C : ℝ) (hT : 1 ≤ T) (hC : 0 < C) :
    (T ^ (1 - (1/(2:ℝ))^k) / (2*C)^k) ^ (Fintype.card ι) ≤
      ∏ i : Fin k, ((coeffBox B ((dyadicRadix T i:ℝ)/C)).ncard : ℝ) := by
  have hn (i : Fin k) : 0 ≤ (dyadicRadix T i:ℝ)/C := by positivity
  calc
    _ ≤ (∏ i : Fin k, ((dyadicRadix T i:ℝ)/C)) ^ (Fintype.card ι) := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← div_div]
      exact div_le_div_of_nonneg_right (dyadicRadix_product_lower T k hT) (by positivity)
    _ ≤ _ := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod (fun i _ ↦ pow_nonneg (hn i) _) (fun i _ ↦ coeffBox_volume_lower B _ (hn i))

/-- Two shell estimates convert to the exact power of the source radius. The exponents u and v
allow the planar proof to spend one factor T in each shell, and the mixed-digit proof to
spend two factors T in its first shell. -/
theorem shell_count_power (T : ℝ) (hT : 0 < T) (k : ℕ) (x y A B a b u v : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hx : T^a ≤ A*T^u*x) (hy : T^b ≤ B*T^v*y) :
    (A*B^k)⁻¹ * T^((a-u)+(b-v)*k) ≤ x*y^k := by
  have single (z C e f : ℝ) (hC : 0 < C) (hz : T^e ≤ C*T^f*z) : T^(e-f)/C ≤ z := by
    rw [Real.rpow_sub hT, div_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hT _) hC)]
    linarith only [hz]
  have xlow := single x A a u hA hx
  have ylow := single y B b v hB hy
  calc
    _ = (T^(a-u)/A) * (T^(b-v)/B)^k := by
      rw [Real.rpow_add hT, Real.rpow_mul_natCast hT.le, div_pow]
      ring
    _ ≤ _ := mul_le_mul xlow (pow_le_pow_left₀ (by positivity) ylow _) (by positivity)
      ((by positivity : 0 ≤ T^(a-u)/A).trans xlow)

/-- Substituting T=q^(1/h)/D gives a constant independent of q, even when e is negative. -/
theorem radius_power (q D : ℝ) (h : ℕ) (hq : 0 < q) (hD : 0 < D) (e : ℝ) :
    (q^(1/(h:ℝ))/D)^e = (D^e)⁻¹ * q^(e/h) := by
  rw [Real.div_rpow (Real.rpow_nonneg hq.le _) hD.le, ← Real.rpow_mul hq.le]
  rw [show (1/(h:ℝ))*e = e/h by ring, div_eq_mul_inv, mul_comm]

/-- Extend a uniform positive bound past a finite cutoff using a one-point matching. -/
theorem normalize_small_q (M : ℕ → ℝ) (S : ℕ → Prop) (a : ℝ) (Q : ℕ) (c : ℝ)
    (hc : 0 < c) (one : ∀ q, S q → 1 ≤ M q)
    (large : ∀ q, S q → Q ≤ q → c*(q:ℝ)^a ≤ M q) :
    ∃ C > 0, ∀ q, 1 ≤ q → S q → C*(q:ℝ)^a ≤ M q := by
  let D := ((Q:ℝ)+1)^max a 0
  have Dp : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min c D⁻¹, lt_min hc (inv_pos.mpr Dp), ?_⟩
  intro q hq hS
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  by_cases hbig : Q ≤ q
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg q) _)).trans (large q hS hbig)
  · apply le_trans _ (one q hS)
    have bounded : (q:ℝ)^a ≤ D :=
      (Real.rpow_le_rpow_of_exponent_le q1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show q ≤ Q+1 by omega)) (le_max_right _ _))
    calc
      _ ≤ D⁻¹ * D := mul_le_mul (min_le_right _ _) bounded (Real.rpow_nonneg (Nat.cast_nonneg _) _) (inv_nonneg.mpr Dp.le)
      _ = 1 := inv_mul_cancel₀ Dp.ne'

end Nikodym
