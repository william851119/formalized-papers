import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace VertexMinor
open Finset Filter Real
open scoped Topology
noncomputable section

/-- The finite parameter estimates used simultaneously for both sides of Theorem 1.4. -/
structure SparseRegime (n : ℕ) (p : ℝ) (k : ℕ) : Prop where
  large : 500≤p*n
  positive : 0<p
  half : p≤1/2
  signal : 1≤p^2*n
  space : (k:ℝ)^2≤n/2
  occupancy : (k:ℝ)^2*p≤1/2
  union_budget : ((k:ℝ)^2+2)*log n≤p*n/200
  one : 1≤n

/-- These finite estimates hold uniformly throughout the printed interval for p. -/
theorem eventually_sparse_regime : ∀ᶠ n : ℕ in atTop, ∀p : ℝ,
    1/sqrt n≤p → p≤(n:ℝ)^(-(1/3:ℝ))/2 → SparseRegime n p ⌊p*sqrt n⌋₊ := by
  have logs := (isLittleO_log_rpow_atTop (r:=1/3) (by norm_num)).bound (by norm_num : (0:ℝ)<1/1000)
  have l := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually logs
  have sqLarge := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 500
  filter_upwards [l,sqLarge,eventually_ge_atTop (1:ℕ)] with n logsmall big hn
  intro p lower upper
  let x := (n:ℝ)^(1/3:ℝ)
  have nh : (1:ℝ)≤n := by exact_mod_cast hn
  have npos : 0<(n:ℝ) := by positivity
  have xp : 0<x := rpow_pos_of_pos npos _
  have xone : 1≤x := one_le_rpow nh (by norm_num)
  have cube : x^3=n := by
    rw [←rpow_natCast,←rpow_mul npos.le]
    norm_num
  have logle : log n≤x/1000 := by
    change ‖log (n:ℝ)‖ ≤ 1/1000 * ‖x‖ at logsmall
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg nh),abs_of_pos xp] at logsmall
    linarith
  have scaled : p*x≤1/2 := by
    rw [rpow_neg npos.le] at upper
    dsimp [x] at xp ⊢
    apply (le_div_iff₀ xp).mp
    linarith [show ((n:ℝ)^(1/3:ℝ))⁻¹/2=(1/2)/(n:ℝ)^(1/3:ℝ) by ring]
  have sqp : 0<sqrt n := sqrt_pos.mpr npos
  have lo := (div_le_iff₀ sqp).mp lower
  have pp : 0<p := (div_pos zero_lt_one sqp).trans_le lower
  have half : p≤1/2 := le_trans (by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr xone)] : p≤p*x) scaled
  have floor := Nat.floor_le (mul_nonneg pp.le sqp.le)
  have floor_sq := pow_le_pow_left₀ (show 0≤(⌊p*sqrt n⌋₊:ℝ) by positivity) floor 2
  have signal := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) lo 2
  rw [mul_pow,Real.sq_sqrt npos.le] at floor_sq signal
  norm_num at signal
  have large : 500≤p*n := by
    have h := mul_le_mul_of_nonneg_right lo sqp.le
    rw [mul_assoc,←sq,sq_sqrt npos.le] at h
    simpa using (show 500≤1*sqrt n from by simpa using big).trans h
  have pcube : p^3*n≤(1/2:ℝ)^3 := by
    have h := pow_le_pow_left₀ (mul_nonneg pp.le xp.le) scaled 3
    rwa [mul_pow,cube] at h
  have plog : p*log n≤1/2000 := by nlinarith [mul_le_mul_of_nonneg_left logle pp.le]
  refine ⟨large,pp,half,signal,?_,?_,?_,hn⟩
  · have h := pow_le_pow_left₀ pp.le half 2
    nlinarith [mul_le_mul_of_nonneg_right h npos.le]
  · nlinarith [mul_le_mul_of_nonneg_right floor_sq pp.le,pcube]
  · have k' : (⌊p*sqrt n⌋₊:ℝ)^2+2≤3*(p^2*n) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right k' (log_nonneg nh),
      mul_le_mul_of_nonneg_right plog (mul_nonneg pp.le npos.le)]

namespace SparseRegime
variable {n k : ℕ} {p : ℝ} (h : SparseRegime n p k)
include h

theorem fit : k^2≤n := by exact_mod_cast (show (k:ℝ)^2≤n by linarith [h.space,show 0≤(n:ℝ) by positivity])

theorem witness_prob : (1-p)^(k^2)≥1/2 := by
  have hb := one_add_mul_le_pow (a:= -p) (by linarith [h.half]) (k^2)
  push_cast at hb
  rw [←sub_eq_add_neg] at hb
  nlinarith [h.occupancy]

theorem mean {m : ℕ} (out : m=n-k^2) :
    p*n/4≤(m:ℝ)*p*(1-p)^(k^2-1) := by
  have lo : (n:ℝ)/2≤m := by rw [out,Nat.cast_sub h.fit,Nat.cast_pow]; linarith [h.space]
  have atom : 1/2≤(1-p)^(k^2-1) := h.witness_prob.trans
    (pow_le_pow_of_le_one (by linarith [h.half]) (by linarith [h.positive]) (Nat.sub_le ..))
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_right lo h.positive.le) atom
    (by norm_num : (0:ℝ)≤1/2) (mul_nonneg (by positivity : 0≤(m:ℝ)) h.positive.le)]

theorem pair_error {μ : ℝ} (hm : p*n/4≤μ) :
    2*exp (-μ/8)+exp (-p*μ^2/4)≤exp (-p*n/100) := by
  have nn : 0≤p*n := mul_nonneg h.positive.le (by positivity)
  have mass := pow_le_pow_left₀ (by linarith : 0≤p*n/4) hm 2
  have l : p*n/64≤p*μ^2/4 := by
    nlinarith [mul_le_mul_of_nonneg_left mass h.positive.le,
      mul_nonneg nn (sub_nonneg.mpr h.signal)]
  have a : exp (-μ/8)≤exp (-p*n/64) := exp_le_exp.mpr (by linarith)
  have b : exp (-p*μ^2/4)≤exp (-p*n/64) := exp_le_exp.mpr (by linarith)
  have g : (3:ℝ)≤exp (p*n*(1/64-1/100)) := by
    linarith [add_one_le_exp (p*n*(1/64-1/100)),h.large]
  calc
    _ ≤ 3*exp (-p*n/64) := by linarith
    _ ≤ exp (p*n*(1/64-1/100))*exp (-p*n/64) := mul_le_mul_of_nonneg_right g (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

theorem paths_error : (n:ℝ)^(k^2+2)*exp (-p*n/100)≤exp (-p*n/200) := by
  have np : 0<(n:ℝ) := by exact_mod_cast h.one
  rw [←exp_log np,←exp_nat_mul,←exp_add,exp_le_exp,exp_log np]
  push_cast
  linarith [h.union_budget]

theorem common_error : (n:ℝ)^(k^2)*exp (-(n:ℝ)/4)≤exp (-(n:ℝ)/8) := by
  have np : 0<(n:ℝ) := by exact_mod_cast h.one
  rw [←exp_log np,←exp_nat_mul,←exp_add,exp_le_exp,exp_log np]
  push_cast
  have logn := log_nonneg (by exact_mod_cast h.one : (1:ℝ)≤n)
  nlinarith [h.union_budget, mul_le_mul_of_nonneg_right h.half np.le]

end SparseRegime
end
end VertexMinor
