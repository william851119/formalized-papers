import Spread.LocalRanks
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Spread
open Filter
open scoped Topology
noncomputable section

/-- The integer threshold representing a strict real degree bound. -/
def threshold (u : ℝ) (n : ℕ) := ⌈u*(n:ℝ)⌉₊

theorem threshold_limit {u : ℝ} (hu : 0≤u) :
    Tendsto (fun n : ℕ => (threshold u n : ℝ)/n) atTop (𝓝 u) :=
  (tendsto_nat_ceil_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop

theorem choose_limit (A : ℕ → ℕ) {u : ℝ} (hA : Tendsto (fun n => (A n:ℝ)/n) atTop (𝓝 u))
    (s : ℕ) : Tendsto (fun n : ℕ => (((A n+s-1).choose s : ℕ):ℝ)/(n:ℝ)^s) atTop
      (𝓝 (u^s/s.factorial)) := by
  have rising (k : ℕ) :
      Tendsto (fun n : ℕ => (((A n).ascFactorial k : ℕ):ℝ)/(n:ℝ)^k) atTop (𝓝 (u^k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := (hA.add (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))).mul ih
      rw [add_zero,←pow_succ'] at t
      apply t.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,pow_succ']
      ring
  have h := (rising s).div_const (s.factorial:ℝ)
  apply h.congr'
  filter_upwards with n
  rw [Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul]
  have hn : (s.factorial:ℝ)≠0 := by positivity
  field_simp

def testVolume (s : ℕ) (u v : ℝ) : ℝ :=
  (v-u)*u^s/s.factorial + u^(s+1)/(s+1).factorial

/-- Claim 4.5 at each fixed positive horizontal cutoff. -/
theorem test_dimension_limit (F : Type*) [Field F] (s : ℕ) {u v : ℝ} (hu : 0<u) (huv : u≤v) :
    Tendsto (fun n : ℕ => (Module.finrank F (testSpace F s (threshold u n) (threshold v n)):ℝ) /
      (n:ℝ)^(s+1)) atTop (𝓝 (testVolume s u v)) := by
  have hU := threshold_limit hu.le
  have hV := threshold_limit (hu.le.trans huv)
  have a := (hV.sub hU).mul (choose_limit (threshold u) hU s)
  have b := choose_limit (threshold u) hU (s+1)
  have res := a.add b
  rw [show (v-u)*(u^s/s.factorial)+u^(s+1)/(s+1).factorial=testVolume s u v by
    unfold testVolume; ring] at res
  apply res.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hpos : 0<threshold u n := Nat.ceil_pos.mpr (mul_pos hu hp)
  have hle : threshold u n ≤ threshold v n := Nat.ceil_mono (mul_le_mul_of_nonneg_right huv hp.le)
  rw [testSpace_dimension F hpos hle,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hle]
  rw [show threshold u n+(s+1)-1=threshold u n+s by omega,pow_succ]
  ring

/-- A normalized remainder of one unit in every horizontal fiber tends to zero. -/
theorem horizontal_remainder_limit (s : ℕ) :
    Tendsto (fun n : ℕ => (((n+s-1).choose s:ℕ):ℝ)/(n:ℝ)^(s+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [show (n:ℝ)≠0 by exact_mod_cast (by omega : n≠0)]
  have t := (choose_limit id h s).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [mul_zero] at t
  exact t.congr (fun n => by dsimp; rw [pow_succ]; ring)

end
end Spread
