import EmptyBoxes.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

namespace EmptyBoxes

/-- An integer approximation to the dimension-dependent point count
per unit of the construction parameter. -/
def budgetFactor (d : ℕ) := 64*d*(d+1)*(Nat.log 2 d+1)

/-- A positive multiple of m just above (b+1)/budgetFactor(d). -/
def budgetScale (d m b : ℕ) := m*((b+1)/(budgetFactor d*m)+1)

theorem budgetScale_bounds {d m b : ℕ} (hd : 0<d) (hm : 0<m) :
    0<budgetScale d m b ∧ m∣budgetScale d m b ∧
      b+1≤budgetFactor d*budgetScale d m b ∧
      budgetFactor d*budgetScale d m b≤b+1+budgetFactor d*m := by
  have pos : 0<budgetFactor d*m := by dsimp [budgetFactor]; positivity
  dsimp [budgetScale]
  refine ⟨by positivity,dvd_mul_right ..,?_,?_⟩
  · rw [←Nat.mul_assoc]
    exact (Nat.lt_mul_div_succ _ pos).le
  · rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_comm (budgetFactor d*m)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

/-- The calibration constants guarantee both the dispersion target and
a point count linear in b plus a dimension-only preprocessing term. -/
theorem budgetFactor_bounds {d : ℕ} (hd : 3≤d) :
    (budgetFactor d:ℝ)≤300*d*(d+1)*Real.log d ∧
      2700*d*(d+1)*Real.log d≤43*(budgetFactor d:ℝ) := by
  let L := Nat.log 2 d
  have dn : d≠0 := by omega
  have dr : (3:ℝ)≤d := by exact_mod_cast hd
  have powLo : (2:ℝ)^L≤d := by exact_mod_cast Nat.pow_log_le_self 2 dn
  have powHi : (d:ℝ)≤(2:ℝ)^(L+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) d).le
  have ll := Real.log_le_log (by positivity : (0:ℝ)<2^L) powLo
  have lh := Real.log_le_log (by linarith : (0:ℝ)<d) powHi
  rw [Real.log_pow] at ll lh
  have half := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have one := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at half one
  have logD : (1/2:ℝ)≤Real.log d := half.trans (Real.log_le_log (by norm_num) (by linarith))
  have lown : Real.log d≤(L:ℝ)+1 := by
    push_cast at lh
    nlinarith only [lh,mul_le_mul_of_nonneg_left one (by positivity : 0≤(L:ℝ)+1)]
  have high : (L:ℝ)+1≤4*Real.log d := by
    nlinarith only [ll,logD,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg L)]
  change ((64*d*(d+1)*(L+1):ℕ):ℝ)≤_ ∧ _≤43*((64*d*(d+1)*(L+1):ℕ):ℝ)
  push_cast
  have nonneg : 0≤(d:ℝ)*(d+1) := by positivity
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left high nonneg, mul_nonneg nonneg (by linarith : 0≤Real.log d)]
  · nlinarith only [mul_le_mul_of_nonneg_left lown nonneg,
      mul_nonneg nonneg (by positivity : 0≤(L:ℝ)+1)]

end EmptyBoxes
