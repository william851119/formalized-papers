import TightJoints.Varieties.ImportanceJoints
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TightJoints.Varieties.Importance
open SetTheory Curves Filter Finset Real
open scoped Classical Topology
noncomputable section
variable {r : ℕ} (k m : Fin r→ℕ) (kp : ∀i,0<k i)

def powerMean (q : ℝ) (N : ℕ) : ℝ :=
  ((∑p : Site m N,(importance k m kp p:ℝ)^q)/(Fintype.card (Site m N):ℝ))^q⁻¹

/-- For any larger exponent and any candidate linear bound, the power
mean on these configurations of genuine degree-one varieties eventually
exceeds that bound. -/
theorem sharp_exponent (large : 1<order m) {q : ℝ} (hq : (((order m:ℝ)-1)⁻¹)<q)
    (C : ℝ) (cpos : 0≤C) :
    ∀ᶠ N : ℕ in atTop, C*(Fintype.card (Site m N):ℝ)<powerMean k m kp q N := by
  let s : ℝ := order m
  have sl : 1<s := by dsimp [s]; exact_mod_cast large
  have qp : 0<q := (inv_pos.mpr (sub_pos.mpr sl)).trans hq
  have high : 1<q*(s-1) := (inv_lt_iff_one_lt_mul₀ (sub_pos.mpr sl)).mp hq
  have epos : 0<s*q-(q+1) := by linarith
  have linear : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (C:=1) tendsto_const_nhds
  have diverge := (tendsto_rpow_atTop epos).comp linear
  filter_upwards [diverge.eventually_gt_atTop (s*(C*s)^q)] with N growth
  let x : ℝ := (N:ℝ)+1
  let J : ℝ := Fintype.card (Site m N)
  let S := ∑p : Site m N,(importance k m kp p:ℝ)^q
  have xp : 0<x := by dsimp [x]; positivity
  have jp : 0<J := Nat.cast_pos.mpr Fintype.card_pos
  have jle : J≤s*x := by
    dsimp [J,s,x]
    rw [site_count]
    push_cast
    linarith only [sl]
  have sx : x^(s*q)≤S := by
    have h := single_le_sum (s:=univ) (f:=fun p : Site m N => (importance k m kp p:ℝ)^q)
      (fun _ _=>rpow_nonneg (Nat.cast_nonneg _) _) (mem_univ none)
    rw [central_importance,Nat.cast_pow,Nat.cast_add_one,←rpow_natCast_mul (by positivity)] at h
    exact h
  have sn : 0≤S := (rpow_pos_of_pos xp _).le.trans sx
  change C*J<(S/J)^q⁻¹
  apply lt_of_not_ge
  intro limit
  have upper := rpow_le_rpow (rpow_nonneg (div_nonneg sn jp.le) _) limit qp.le
  rw [rpow_inv_rpow (div_nonneg sn jp.le) qp.ne'] at upper
  have main := (div_le_iff₀ jp).mp upper
  have xle : x^(s*q)≤ (s*(C*s)^q)*x^(q+1) := calc
    _ ≤ (C*J)^q*J := sx.trans main
    _ ≤ (C*(s*x))^q*(s*x) :=
      mul_le_mul (rpow_le_rpow (mul_nonneg cpos jp.le) (mul_le_mul_of_nonneg_left jle cpos) qp.le)
        jle jp.le (rpow_nonneg (mul_nonneg cpos (mul_nonneg (by linarith) xp.le)) _)
    _ = _ := by
      rw [←mul_assoc C s x,mul_rpow (mul_nonneg cpos (by linarith)) xp.le,rpow_add_one xp.ne']
      ring
  change s*(C*s)^q<x^(s*q-(q+1)) at growth
  rw [rpow_sub xp] at growth
  exact (not_lt_of_ge xle) ((lt_div_iff₀ (rpow_pos_of_pos xp _)).mp growth)

end
end TightJoints.Varieties.Importance
