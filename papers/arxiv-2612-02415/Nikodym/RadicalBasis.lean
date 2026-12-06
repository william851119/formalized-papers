import Nikodym.RadicalTower
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

namespace Nikodym

/-- A basis index records which of the first n square roots occur. -/
def BasisIndex : ℕ → Type
  | 0 => Unit
  | n+1 => BasisIndex n × Fin 2

instance basisIndexFintype : (n : ℕ) → Fintype (BasisIndex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := basisIndexFintype n
    inferInstanceAs (Fintype (BasisIndex n × Fin 2))

theorem card_basisIndex (n : ℕ) : Fintype.card (BasisIndex n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (BasisIndex n × Fin 2) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

noncomputable def radicalBasis (p : ℕ → ℕ) : (n : ℕ) →
    Module.Basis (BasisIndex n) ℤ (radicalOrder p n)
  | 0 => Module.Basis.singleton Unit ℤ
  | n+1 => by
    change Module.Basis (BasisIndex n × Fin 2) ℤ (QuadraticAlgebra (radicalOrder p n) (p n : radicalOrder p n) 0)
    exact (radicalBasis p n).smulTower (QuadraticAlgebra.basis (p n : radicalOrder p n) 0)

/-- Reduction using one specified root of each radicand. -/
def radicalReduction (p : ℕ → ℕ) {K : Type*} [CommRing K] (u : ℕ → K)
    (hu : ∀ i, u i^2 = p i) : (n : ℕ) → radicalOrder p n →+* K
  | 0 => Int.castRingHom K
  | n+1 => evalQuadratic (radicalReduction p u hu n) (p n : radicalOrder p n) (u n)
      (by rw [map_natCast, hu])

/-- Reducing a zero factor forces the norm to vanish modulo the same modulus. -/
theorem radicalReduction_norm (p : ℕ → ℕ) {K : Type*} [CommRing K] (u : ℕ → K)
    (hu : ∀ i, u i^2 = p i) (n : ℕ) (x : radicalOrder p n)
    (hx : radicalReduction p u hu n x = 0) : (towerNorm p n x : K) = 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    apply ih
    have H : radicalReduction p u hu n x.re + radicalReduction p u hu n x.im * u n = 0 := hx
    simp only [map_sub, map_pow, map_mul, map_natCast]
    rw [← hu n, eq_neg_of_add_eq_zero_left H]
    ring

theorem radicalReduction_dvd_norm (p : ℕ → ℕ) (q : ℕ) (u : ℕ → ZMod q)
    (hu : ∀ i, u i^2 = p i) (n : ℕ) (x : radicalOrder p n)
    (hx : radicalReduction p u hu n x = 0) : (q:ℤ) ∣ towerNorm p n x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (radicalReduction_norm p u hu n x hx)

end Nikodym
