import Nikodym.FixedOrder
import Mathlib.Algebra.Field.ZMod

/-! Uniformity in the prime q and the harmless adjustment for bounded q in Lemmas 3.1 and 3.4. -/

namespace Nikodym

noncomputable def primeProductIM (d q : ℕ) : ℕ :=
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    productIM (ZMod q) d
  else 0

@[simp] theorem primeProductIM_eq (d q : ℕ) [Fact q.Prime] :
    primeProductIM d q = productIM (ZMod q) d := by
  simp [primeProductIM, Fact.out (p:=q.Prime)]

/-- An explicit field-size cutoff suffices for any fixed minimum radius. -/
theorem radius_large_of_card (q h : ℕ) (hh : 0 < h) (D L : ℝ) (hD : 0 < D) (hL : 0 ≤ L)
    (cut : ⌈(D*L)^h⌉₊ ≤ q) : L ≤ (q:ℝ)^(1/(h:ℝ))/D := by
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have b : (D*L)^h ≤ (q:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr cut)
  apply (le_div_iff₀ hD).mpr
  calc
    _ = ((D*L)^h)^(1/(h:ℝ)) := by
      rw [← Real.rpow_natCast_mul (mul_nonneg hD.le hL), mul_one_div_cancel hn, Real.rpow_one, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hD.le hL) _) b (by positivity)

/-- If the construction works above a fixed lattice scale, it yields one uniform positive
constant for every eligible prime. One-point product matchings cover the smaller primes. -/
theorem prime_fixed_order_bound (k h : ℕ) (hh : 0 < h) (D L A e : ℝ)
    (hD : 0 < D) (hL : 0 ≤ L) (hA : 0 < A) (eligible : ℕ → Prop)
    (large : ∀ (q : ℕ) [Fact q.Prime], eligible q → L ≤ (q:ℝ)^(1/(h:ℝ))/D →
      A*((q:ℝ)^(1/(h:ℝ))/D)^e ≤ (productIM (ZMod q) (k+1) : ℝ)) :
    ∃ c > 0, ∀ (q : ℕ) [Fact q.Prime], eligible q →
      c*(q:ℝ)^(e/h) ≤ (productIM (ZMod q) (k+1) : ℝ) := by
  let S (q : ℕ) := q.Prime ∧ eligible q
  let M (q : ℕ) := (primeProductIM (k+1) q : ℝ)
  let Q := ⌈(D*L)^h⌉₊
  have cpos : 0 < A*(D^e)⁻¹ := mul_pos hA (inv_pos.mpr (Real.rpow_pos_of_pos hD _))
  have small (q : ℕ) (hS : S q) : 1 ≤ M q := by
    letI : Fact q.Prime := ⟨hS.1⟩
    simpa only [M, primeProductIM_eq, Nat.one_le_cast] using one_le_productIM (ZMod q) k
  have big (q : ℕ) (hS : S q) (cut : Q ≤ q) : A*(D^e)⁻¹*(q:ℝ)^(e/h) ≤ M q := by
    letI : Fact q.Prime := ⟨hS.1⟩
    have eq := radius_power q D h (by exact_mod_cast hS.1.pos) hD e
    have bound := large q hS.2 (radius_large_of_card q h hh D L hD hL cut)
    simpa only [eq, ← mul_assoc, M, primeProductIM_eq] using bound
  obtain ⟨c,hc,bound⟩ := normalize_small_q M S (e/h) Q _ cpos small big
  refine ⟨c,hc,?_⟩
  intro q hq good
  simpa only [M, primeProductIM_eq] using bound q hq.out.pos ⟨hq.out,good⟩

end Nikodym
