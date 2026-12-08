import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VertexMinor.Mixing
open Real Finset

private theorem pow_two_linear (x : ℝ) (hx : 0≤x) : 1-x≤(2:ℝ)^(-x) := by
  apply (Real.one_sub_le_exp_neg x).trans
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have logBound : log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr logBound)]

/-- Absorb the lost integer part of the bias exponent into a factor of four. -/
theorem coefficient_bound {q z : ℝ} (hq : 0≤q) (half : q≤1/2) (hz : 0≤z) :
    (1-2*q^2)^(z-1) ≤ 4*(2:ℝ)^(-2*q^2*z) := by
  have a : 1/4≤1-2*q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr half) (add_nonneg hq (by norm_num : (0:ℝ)≤1/2))]
  have pos : 0<1-2*q^2 := by linarith
  rw [Real.rpow_sub pos,Real.rpow_one]
  apply (div_le_iff₀ pos).mpr
  have b := Real.rpow_le_rpow pos.le (pow_two_linear (2*q^2) (by positivity)) hz
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at b
  have powers : -(2*q^2)*z=(-2*q^2*z) := by ring
  rw [powers] at b
  have nonneg : 0≤(2:ℝ)^(-2*q^2*z) := by positivity
  nlinarith [mul_nonneg nonneg (sub_nonneg.mpr a)]

private theorem finite_geometric {z : ℝ} (nonneg : 0≤z) (small : z≤1/2) (n : ℕ) :
    ∑ a∈range n,z^a≤2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ' (f:=fun a => z^a)]
    simp only [pow_succ,pow_zero,←sum_mul]
    nlinarith [mul_nonneg nonneg (sub_nonneg.mpr ih)]

/-- The finite rank sum in Lemma 3.1. The edgeless graph is excluded before
applying the positive-rank count. -/
theorem rank_sum {s r : ℕ} {q : ℝ} (hs : 1≤s) (small : (s:ℝ)≤q^2*r/6) :
    (∑ i∈range s, (2:ℝ)^(((s:ℝ)-2*q^2*r/6)*((i:ℝ)+1)))/2 ≤
      (2:ℝ)^(-(q^2*r/6)) := by
  let E := (s:ℝ)-2*q^2*r/6
  let z := (2:ℝ)^E
  have pos : 0≤z := by dsimp [z]; positivity
  have hs' : (1:ℝ)≤s := by exact_mod_cast hs
  have le : E ≤ -1 := by dsimp [E]; linarith
  have small_z : z≤1/2 := by
    calc z ≤ (2:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) le
         _ = _ := by norm_num
  have term (i : ℕ) : (2:ℝ)^(E*((i:ℝ)+1))=z^i*z := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    norm_cast
  change (∑ i∈range s, (2:ℝ)^(E*((i:ℝ)+1)))/2≤_
  simp_rw [term]
  rw [←sum_mul]
  have tail := finite_geometric pos small_z s
  apply le_trans (b:=z)
  · nlinarith [mul_nonneg pos (sub_nonneg.mpr tail)]
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [E]
    linarith

end VertexMinor.Mixing
