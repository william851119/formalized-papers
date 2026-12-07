import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Choose

namespace Oddtown
open Finset
open scoped Classical

/-- An integer dependence may be made primitive at p by repeatedly
dividing all coefficients by p. -/
theorem independent_of_dvd_relations {ι κ : Type*} [Fintype ι]
    (p : ℕ) (hp : 2≤p) (U : ι → κ → ℤ)
    (divides : ∀ c : ι→ℤ, (∑ i, c i • U i)=0 → ∀ i, (p:ℤ)∣c i) :
    LinearIndependent ℤ U := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  generalize key : (c i).natAbs=m
  induction m using Nat.strong_induction_on generalizing c with
  | h m ih =>
    by_contra nonzero
    choose b equal using divides c hc
    have relation : (∑ j, b j • U j)=0 := by
      ext x
      have val := congrFun hc x
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,equal,mul_assoc,←mul_sum] at val
      have nz : (p:ℤ)≠0 := by omega
      simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using (mul_eq_zero.mp val).resolve_left nz
    have bn : b i ≠ 0 := fun h => nonzero (by simp [equal i,h])
    have lt : (b i).natAbs < m := by
      rw [←key,equal,Int.natAbs_mul,Int.natAbs_natCast]
      have twice := Nat.mul_le_mul_right (b i).natAbs hp
      have positive := Int.natAbs_pos.mpr bn
      omega
    exact bn (ih _ lt b relation rfl)

end Oddtown
