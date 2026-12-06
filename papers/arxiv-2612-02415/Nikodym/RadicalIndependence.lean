import Nikodym.RadicalTower
import Nikodym.SquareClasses
import Mathlib.Tactic.LinearCombination

/-! Square-class descent in the successive quadratic extensions. -/

namespace Nikodym

private def NoSquareRatio (R : Type*) [CommRing R] (t : ℕ) : Prop :=
  ∀ a b : R, b ≠ 0 → a^2 ≠ (t:R)*b^2

private theorem quadratic_injective {R : Type*} [CommRing R] (φ : R →+* ℝ)
    (inj : Function.Injective φ) (p : ℕ) (u : ℝ) (root : u^2 = φ (p:R))
    (nonsquare : NoSquareRatio R p) : Function.Injective (evalQuadratic φ (p:R) u root) := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx ↦ ?_)
  have zero : φ x.re + φ x.im*u = 0 := hx
  have im : x.im = 0 := by
    by_contra ne
    apply nonsquare x.re x.im ne
    apply inj
    simp only [map_pow, map_mul]
    rw [← root, eq_neg_of_add_eq_zero_left zero]
    ring
  apply QuadraticAlgebra.ext
  · apply inj
    simpa [im] using zero
  · exact im

/-- Rationalize the denominator in (x/y)²=t. The mixed coefficient 2AB vanishes,
so either t or pt was a square ratio already in the preceding ring. -/
private theorem quadratic_noSquareRatio {R : Type*} [CommRing R] (φ : R →+* ℝ)
    (inj : Function.Injective φ) (p t : ℕ) (hp : NoSquareRatio R p)
    (ht : NoSquareRatio R t) (hpt : NoSquareRatio R (p*t)) :
    NoSquareRatio (QuadraticAlgebra R (p:R) 0) t := by
  intro x y hy hxy
  let conj : QuadraticAlgebra R (p:R) 0 := ⟨y.re, -y.im⟩
  let C := y.re^2-(p:R)*y.im^2
  have hC : C ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    by_cases hb : y.im = 0
    · have e : (φ y.re)^2 = 0 := by
        simpa [hb] using congrArg φ eq
      have ha : y.re = 0 := inj (by simp [show φ y.re = 0 by nlinarith])
      exact hy (QuadraticAlgebra.ext ha hb)
    · exact hp _ _ hb eq
  have clearDen : y * conj = QuadraticAlgebra.mk C 0 := by
    ext <;> simp [conj,C,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
  let z := x * conj
  have sq : z^2 = (t : QuadraticAlgebra R (p:R) 0)*(QuadraticAlgebra.mk C 0)^2 := by
    dsimp only [z]
    rw [← clearDen, mul_pow, hxy, mul_pow]
    ring
  have hre := congrArg QuadraticAlgebra.re sq
  have him := congrArg QuadraticAlgebra.im sq
  simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast,zero_mul,mul_zero,add_zero] at hre him
  have hprod : φ z.re * φ z.im = 0 := by
    have e := congrArg φ him
    simp only [map_add,map_mul,map_zero] at e
    linarith only [e]
  rcases mul_eq_zero.mp hprod with ha | hb
  · have hzero : z.re = 0 := inj (by simpa using ha)
    simp only [hzero,zero_mul,zero_add] at hre
    apply hpt ((p:R)*z.im) C hC
    push_cast
    linear_combination (p:R)*hre
  · have hzero : z.im = 0 := inj (by simpa using hb)
    apply ht z.re C hC
    simpa [hzero,pow_two] using hre

private theorem radical_induction (p : ℕ → ℕ) (n : ℕ) (indep : IndependentRadicands p n)
    (s : Signs n) : Function.Injective (realEval p n s) ∧
      ∀ t, AvoidRationalSquare p n t → NoSquareRatio (radicalOrder p n) t := by
  induction n with
  | zero =>
    refine ⟨?_,fun _ ht ↦ ht⟩
    change Function.Injective (Int.castRingHom ℝ)
    exact Int.cast_injective
  | succ n ih =>
    obtain ⟨inj,rat⟩ := ih indep.1 s.1
    have hp := rat (p n) indep.2
    constructor
    · apply quadratic_injective _ inj _ _ _ hp
      rw [map_natCast]
      split <;> simp [Real.sq_sqrt (Nat.cast_nonneg (p n) : (0:ℝ) ≤ p n)]
    · intro t h
      exact quadratic_noSquareRatio _ inj _ t hp (rat t h.1) (rat _ h.2)

/-- Every real sign choice embeds the order when the square classes are independent. -/
theorem realEval_injective (p : ℕ → ℕ) (n : ℕ) (indep : IndependentRadicands p n)
    (s : Signs n) : Function.Injective (realEval p n s) := (radical_induction p n indep s).1

end Nikodym
