import BoxDichotomy.BicliqueCover
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

namespace BoxDichotomy.Cover
open Filter Real
open scoped Topology
noncomputable section

/-- After fixing d, the polynomial in log b in the biclique-cover count
is absorbed by either of the two size reductions in Proposition 4.4. -/
theorem exists_scale (d : ℕ) : ∃ b : ℕ, 2≤b ∧ (countBound d b)^2≤b^3 ∧ (countBound d b)^3≤b^4 := by
  let D := 5*32^d*2^(d-1)
  have Dpos : 0<D := by dsimp [D]; positivity
  have close := (tendsto_pow_const_div_const_pow_of_one_lt ((d-1)*3) (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (show (0:ℝ)<1/(D:ℝ)^3 by positivity)
  obtain ⟨m,big,limit⟩ := (close.and (eventually_ge_atTop (4:ℕ))).exists
  let b := 2^m
  let X := D*m^(d-1)
  have xpos : 0<X := by dsimp [X]; positivity
  have bp : (0:ℝ)<2^m := by positivity
  have dp : (0:ℝ)<(D:ℝ)^3 := by positivity
  have small : X^3 ≤ b := by
    change (m:ℝ)^((d-1)*3)/(2:ℝ)^m<1/(D:ℝ)^3 at big
    have h := (div_lt_div_iff₀ bp dp).mp big
    rw [one_mul, pow_mul, mul_comm, ←mul_pow] at h
    exact_mod_cast h.le
  have height : Nat.log 2 (2*b+1)≤m+2 := by
    apply le_trans (Nat.log_mono_right (b:=2) (n:=2*b+1) (m:=2^(m+2)) ?_)
    · simp
    · dsimp [b]; rw [pow_add]; have := Nat.one_le_two_pow (n:=m); omega
  have count : countBound d b≤b*X := by
    have logs : Nat.log 2 (2*b+1)+1+1≤2*m := by omega
    calc
      _ ≤ 5*b*(32^d*(2*m)^(d-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logs _))
      _ = _ := by dsimp [X,D]; rw [mul_pow]; ring
  have small₂ : X^2≤b := (Nat.pow_le_pow_right xpos (by decide : 2≤3)).trans small
  refine ⟨b,?_,?_,?_⟩
  · dsimp [b]
    calc 2 = 2^1 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · calc _ ≤ (b*X)^2 := Nat.pow_le_pow_left count _
         _ = b^2*X^2 := mul_pow ..
         _ ≤ b^2*b := Nat.mul_le_mul_left _ small₂
         _ = _ := by ring
  · calc _ ≤ (b*X)^3 := Nat.pow_le_pow_left count _
         _ = b^3*X^3 := mul_pow ..
         _ ≤ b^3*b := Nat.mul_le_mul_left _ small
         _ = _ := by ring

end
end BoxDichotomy.Cover
