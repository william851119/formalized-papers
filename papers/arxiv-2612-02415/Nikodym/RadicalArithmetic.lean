import Nikodym.SquareClasses
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Coprime squarefree radicands represent independent square classes over the rationals. -/

namespace Nikodym

/-- A squarefree natural number above one cannot become a square in the rationals. -/
theorem nonsquare_cross_product {t : ℕ} (sf : Squarefree t) (large : 1 < t)
    (a b : ℤ) (nb : b ≠ 0) : a^2 ≠ (t:ℤ)*b^2 := by
  intro eq
  have rb : (b:ℚ) ≠ 0 := by exact_mod_cast nb
  have rq : IsSquare (t:ℚ) := by
    refine ⟨(a:ℚ)/(b:ℚ), ?_⟩
    have cast : (a:ℚ)^2 = (t:ℚ)*(b:ℚ)^2 := by exact_mod_cast eq
    field_simp
    linarith only [cast]
  obtain ⟨u,rfl⟩ := Rat.isSquare_natCast_iff.mp rq
  have one : u = 1 := Nat.isUnit_iff.mp (sf u (dvd_refl _))
  simp [one] at large

private theorem avoid_of_coprime (p : ℕ → ℕ) (n : ℕ)
    (gt : ∀ i < n, 1 < p i) (sf : ∀ i < n, Squarefree (p i))
    (apart : ∀ i < n, ∀ j < n, i ≠ j → (p i).Coprime (p j))
    (t : ℕ) (tgt : 1 < t) (tsf : Squarefree t) (tcop : ∀ i < n, (p i).Coprime t) :
    AvoidRationalSquare p n t := by
  induction n generalizing t with
  | zero => exact nonsquare_cross_product tsf tgt
  | succ n ih =>
    have gt' i (hi : i < n) := gt i (Nat.lt_succ_of_lt hi)
    have sf' i (hi : i < n) := sf i (Nat.lt_succ_of_lt hi)
    have cop' i (hi : i < n) j (hj : j < n) := apart i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
    constructor
    · exact ih gt' sf' cop' t tgt tsf (fun i hi ↦ tcop i (Nat.lt_succ_of_lt hi))
    · apply ih gt' sf' cop' (p n*t)
      · exact one_lt_mul (gt n (Nat.lt_succ_self _)).le tgt
      · exact (Nat.squarefree_mul (tcop n (Nat.lt_succ_self _))).mpr ⟨sf n (Nat.lt_succ_self _),tsf⟩
      · intro i hi
        exact Nat.coprime_mul_iff_right.mpr ⟨apart _ (Nat.lt_succ_of_lt hi) _ (Nat.lt_succ_self _) hi.ne,
          tcop _ (Nat.lt_succ_of_lt hi)⟩

/-- Pairwise coprimality, squarefreeness, and the source's strict lower bound on each radicand
supply the square-class hypotheses required by the tower. -/
theorem independentRadicands_of_coprime_squarefree (p : ℕ → ℕ) (n : ℕ)
    (gt : ∀ i < n, 1 < p i) (sf : ∀ i < n, Squarefree (p i))
    (apart : ∀ i < n, ∀ j < n, i ≠ j → (p i).Coprime (p j)) : IndependentRadicands p n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have gt' i (hi : i < n) := gt i (Nat.lt_succ_of_lt hi)
    have sf' i (hi : i < n) := sf i (Nat.lt_succ_of_lt hi)
    have cop' i (hi : i < n) j (hj : j < n) := apart i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)
    exact ⟨ih gt' sf' cop', avoid_of_coprime p n gt' sf' cop' (p n) (gt _ (Nat.lt_succ_self _))
      (sf _ (Nat.lt_succ_self _)) (fun i hi ↦ apart _ (Nat.lt_succ_of_lt hi) _ (Nat.lt_succ_self _) hi.ne)⟩

end Nikodym
