import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Ring

/-! The integral tower obtained by adjoining the square roots in §3.2. -/

namespace Nikodym

open scoped BigOperators

def evalQuadratic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : R) (u : S) (root : u^2 = φ a) : QuadraticAlgebra R a 0 →+* S where
  toFun x := φ x.re + φ x.im*u
  map_zero' := by simp
  map_one' := by change φ 1 + φ 0 * u = 1; simp
  map_add' x y := by change φ (x.re+y.re) + φ (x.im+y.im)*u = _; simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add, map_mul]
    rw [← root]
    ring

/-- Successively adjoin roots of X²−pᵢ to the integers. -/
def radicalOrder (p : ℕ → ℕ) : ℕ → CommRingCat
  | 0 => CommRingCat.of ℤ
  | n+1 => CommRingCat.of (QuadraticAlgebra (radicalOrder p n) (p n : radicalOrder p n) 0)

def Signs : ℕ → Type
  | 0 => Unit
  | n+1 => Signs n × Bool

instance signsFintype : (n : ℕ) → Fintype (Signs n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := signsFintype n
    inferInstanceAs (Fintype (Signs n × Bool))

theorem card_signs (n : ℕ) : Fintype.card (Signs n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Signs n × Bool) = _
    rw [Fintype.card_prod, ih, Fintype.card_bool, pow_succ]

noncomputable def realEval (p : ℕ → ℕ) : (n : ℕ) → Signs n → radicalOrder p n →+* ℝ
  | 0, _ => Int.castRingHom ℝ
  | n+1, s => by
    let φ := realEval p n s.1
    let u := if s.2 then Real.sqrt (p n) else -Real.sqrt (p n)
    exact evalQuadratic φ (p n : radicalOrder p n) u (by
      simp only [u, map_natCast]
      split <;> simp [Real.sq_sqrt (Nat.cast_nonneg (p n) : (0:ℝ) ≤ p n)])

def towerTrace (p : ℕ → ℕ) : (n : ℕ) → radicalOrder p n → ℤ
  | 0, x => x
  | n+1, x => 2*towerTrace p n x.re

def towerNorm (p : ℕ → ℕ) : (n : ℕ) → radicalOrder p n → ℤ
  | 0, x => x
  | n+1, x => towerNorm p n (x.re^2 - (p n : radicalOrder p n)*x.im^2)

/-- Pairing the two signs at the last generator proves integrality of the trace. -/
theorem sum_realEval (p : ℕ → ℕ) (n : ℕ) (x : radicalOrder p n) :
    (∑ s : Signs n, realEval p n s x) = (towerTrace p n x : ℝ) := by
  induction n with
  | zero => simp [Signs, realEval, towerTrace]; rfl
  | succ n ih =>
    change (∑ s : Signs n × Bool, realEval p (n+1) s x) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ s : Signs n, 2 * realEval p n s x.re := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Fintype.sum_bool]
        simp [realEval, evalQuadratic]
        ring
      _ = _ := by rw [← Finset.mul_sum, ih]; simp [towerTrace]

/-- Multiplying over all the sign choices yields the recursively computed integer norm. -/
theorem prod_realEval (p : ℕ → ℕ) (n : ℕ) (x : radicalOrder p n) :
    (∏ s : Signs n, realEval p n s x) = (towerNorm p n x : ℝ) := by
  induction n with
  | zero => simp [Signs, realEval, towerNorm]; rfl
  | succ n ih =>
    change (∏ s : Signs n × Bool, realEval p (n+1) s x) = _
    rw [Fintype.prod_prod_type]
    calc
      _ = ∏ s : Signs n, realEval p n s (x.re^2 - (p n : radicalOrder p n)*x.im^2) := by
        apply Finset.prod_congr rfl
        intro s _
        rw [Fintype.prod_bool]
        simp only [realEval, evalQuadratic, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Bool.false_eq_true, if_true, if_false, map_sub, map_pow, map_mul, map_natCast]
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (p n) : (0:ℝ) ≤ p n),
          congrArg (fun r : ℝ => r*(realEval p n s x.im)^2)
            (Real.sq_sqrt (Nat.cast_nonneg (p n) : (0:ℝ) ≤ p n))]
      _ = _ := ih _

end Nikodym
