import HypergraphJoints.Weights
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Factorial.BigOperators

namespace HypergraphJoints.Sharp
open Finset Filter Real CliquePowers.Entropy
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} (H : Pattern d r) {w : H.Edge → ℝ} (hw : H.Covers w)

private theorem choose_limit (k : ℕ) : Tendsto (fun m : ℕ => (m.choose k : ℝ) / (m : ℝ)^k)
    atTop (𝓝 ((k.factorial : ℝ)⁻¹)) := by
  have each (j : ℕ) : Tendsto (fun m : ℕ => 1 - (j : ℝ) / m) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
  have lim := (tendsto_finsetProd (range k) (fun j _ => each j)).div_const (k.factorial : ℝ)
  simp only [prod_const_one,one_div] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (max k 1)] with m hm
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have fac : (0 : ℝ) < k.factorial := by positivity
  have factors (j : ℕ) (hj : j∈range k) : 1 - (j : ℝ) / m = ((m-j : ℕ) : ℝ) / m := by
    rw [Nat.cast_sub (by have := mem_range.mp hj; omega), sub_div, div_self mp.ne']
  rw [prod_congr rfl factors,prod_div_distrib,prod_const,card_range,←Nat.cast_prod,
    ←Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

def arrangementLog := ∑ i, H.subtotal w i *
  (log (d.choose (d - H.dim i) : ℝ) - nats (H.edgeLaw hw i))

theorem ratio_constant :
    exp (arrangementLog H hw) * (d.factorial : ℝ)⁻¹ /
      (∏ i, (((d-H.dim i).factorial : ℝ)⁻¹) ^ H.subtotal w i) = H.jointConstant w := by
  have dpos : 0 < (d.factorial : ℝ) := by positivity
  have cp (i : Fin r) : 0 < (d.choose (d-H.dim i) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le ..))
  have fp (i : Fin r) : 0 < ((d-H.dim i).factorial : ℝ) := by positivity
  have kp (i : Fin r) : 0 < ((H.dim i).factorial : ℝ) := by positivity
  have count (i : Fin r) : log (d.choose (d - H.dim i) : ℝ) =
      log (d.factorial : ℝ) - log ((d-H.dim i).factorial : ℝ) - log ((H.dim i).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le d (H.dim i))
    rw [Nat.sub_sub_self (H.dim_lt i).le] at h
    have casted : (d.choose (d-H.dim i) : ℝ) * (d-H.dim i).factorial * (H.dim i).factorial = d.factorial := by
      exact_mod_cast h
    have logs := congrArg log casted
    rw [log_mul (mul_pos (cp i) (fp i)).ne' (kp i).ne',log_mul (cp i).ne' (fp i).ne'] at logs
    linarith
  have denominator : 0 < ∏ i, (((d-H.dim i).factorial : ℝ)⁻¹) ^ H.subtotal w i :=
    prod_pos fun i _ => rpow_pos_of_pos (inv_pos.mpr (fp i)) _
  apply log_injOn_pos (div_pos (mul_pos (exp_pos _) (inv_pos.mpr dpos)) denominator) (H.constant_pos hw)
  rw [log_div (mul_pos (exp_pos _) (inv_pos.mpr dpos)).ne' denominator.ne',
    log_mul (exp_pos _).ne' (inv_pos.mpr dpos).ne',log_exp,log_inv,
    log_prod (fun i _ => (rpow_pos_of_pos (inv_pos.mpr (fp i)) _).ne'),
    H.log_constant hw]
  simp only [arrangementLog,count,log_rpow (inv_pos.mpr (fp _)),log_inv,mul_sub,
    sum_sub_distrib, mul_neg, sum_neg_distrib, ←sum_mul,H.sum_subtotal]
  ring

theorem ratio_limit (exactCover : ∀ j, H.load w j = 1) :
    Tendsto (fun m : ℕ => (m.choose d : ℝ) * exp (arrangementLog H hw) /
      (∏ i, (m.choose (d-H.dim i) : ℝ) ^ H.subtotal w i)) atTop (𝓝 (H.jointConstant w)) := by
  have pos (i : Fin r) : 0 < (((d-H.dim i).factorial : ℝ)⁻¹) := by positivity
  have lim := ((choose_limit d).const_mul (exp (arrangementLog H hw))).div
    (tendsto_finsetProd univ (fun i _ => (choose_limit (d-H.dim i)).rpow_const (p := H.subtotal w i) (Or.inl (pos i).ne')))
    (prod_pos (fun i _ => rpow_pos_of_pos (pos i) _)).ne'
  rw [ratio_constant] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have cancel : (∏ i, ((m : ℝ) ^ (d-H.dim i)) ^ H.subtotal w i) = (m : ℝ)^d := by
    simp_rw [←rpow_natCast_mul mp.le]
    rw [←Real.rpow_sum_of_pos mp]
    have exps := H.exact_load_sum exactCover
    simp_rw [mul_comm (H.subtotal w _) _] at exps
    rw [exps, rpow_natCast]
  change exp _ * ((m.choose d : ℝ) / (m : ℝ)^d) /
    (∏ i, ((m.choose (d-H.dim i) : ℝ) / (m : ℝ)^(d-H.dim i)) ^ H.subtotal w i) = _
  have parts (i : Fin r) := Real.div_rpow (show 0 ≤ (m.choose (d-H.dim i) : ℝ) from Nat.cast_nonneg _)
    (pow_nonneg mp.le (d-H.dim i)) (H.subtotal w i)
  simp only [parts, prod_div_distrib, cancel]
  let B := ∏ i, (m.choose (d-H.dim i) : ℝ) ^ H.subtotal w i
  change exp _ * (_ / (m : ℝ)^d) / (B/(m : ℝ)^d) = _ * _ / B
  by_cases zero : B = 0
  · simp [zero]
  · field_simp

end
end HypergraphJoints.Sharp
