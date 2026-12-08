import NearlyEven.ScalarRecurrence
import NearlyEven.ScanScale

namespace NearlyEven.Sizes
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The admissible suffix family for a child of size m fits its defining
exponential size bound, uniformly over s ≤ m^(4/3). -/
theorem child_eventually : ∀ᶠ s : ℕ in atTop, ∀m : ℕ, (s:ℝ)≤(m:ℝ)^(4/3:ℝ) →
    s≤m^2 ∧ ((s:ℝ)+1)^(2*⌈sqrt (s:ℝ)⌉₊+1)≤exp ((m:ℝ)^(3/4:ℝ)) := by
  have small := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)).bound
    (by norm_num : (0:ℝ)<1/10)
  filter_upwards [eventually_ge_atTop (2:ℕ),small] with s hs logb
  intro m sm
  have two : (2:ℝ)≤s := by exact_mod_cast hs
  have sp : 0<(s:ℝ) := by linarith
  have one : (1:ℝ)≤s := by linarith
  have hm : 0<m := by
    by_contra! no
    have mz : m=0 := by omega
    simp [mz,zero_rpow (by norm_num : (4/3:ℝ)≠0)] at sm
    omega
  have mo : (1:ℝ)≤m := by exact_mod_cast hm
  constructor
  · have x := sm.trans (rpow_le_rpow_of_exponent_le mo (by norm_num : (4/3:ℝ)≤(2:ℕ)))
    rw [rpow_natCast] at x
    exact_mod_cast x
  · have logs := log_nonneg one
    change ‖log (s:ℝ)‖≤(1/10:ℝ)*‖(s:ℝ)^(1/16:ℝ)‖ at logb
    rw [Real.norm_eq_abs,abs_of_nonneg logs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg sp.le _)] at logb
    have lb : log ((s:ℝ)+1)≤2*log s := by
      have h := log_le_log (by positivity : 0<(s:ℝ)+1) (show (s:ℝ)+1≤(s:ℝ)^2 by nlinarith [sq_nonneg ((s:ℝ)-2)])
      simpa only [log_pow,Nat.cast_ofNat] using h
    have root : 1≤sqrt (s:ℝ) := le_sqrt_of_sq_le (by simpa using one)
    have ceil := Nat.ceil_lt_add_one (sqrt_nonneg (s:ℝ))
    have count : ((2*⌈sqrt (s:ℝ)⌉₊+1:ℕ):ℝ)≤5*sqrt s := by push_cast; linarith
    have bound := mul_le_mul (lb.trans (mul_le_mul_of_nonneg_left logb (by norm_num))) count
      (Nat.cast_nonneg _) (by positivity)
    rw [sqrt_eq_rpow] at bound
    have coeff : 2*(1/10*(s:ℝ)^(1/16:ℝ))*(5*(s:ℝ)^(1/2:ℝ))=(s:ℝ)^(9/16:ℝ) := by
      rw [show (9/16:ℝ)=1/16+1/2 by norm_num,rpow_add sp]; ring
    rw [coeff] at bound
    have transfer := rpow_le_rpow sp.le sm (by norm_num : (0:ℝ)≤9/16)
    rw [←rpow_mul (Nat.cast_nonneg _),show (4/3:ℝ)*(9/16)=3/4 by norm_num] at transfer
    rw [←rpow_natCast,rpow_def_of_pos (by positivity : 0<(s:ℝ)+1),exp_le_exp]
    simpa only [sqrt_eq_rpow] using bound.trans transfer

private theorem polynomial_cost :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)*((n:ℝ)^2+n)^2≤exp ((n:ℝ)^(3/4:ℝ)) := by
  have h := EvenDegeneracy.Asymptotics.exp_dominates_polynomial (by norm_num : (0:ℝ)<3/4) zero_lt_one 6
  filter_upwards [h,eventually_ge_atTop (4:ℕ)] with n bound large
  rw [one_mul] at bound
  have size : (4:ℝ)≤n := by exact_mod_cast large
  have np : (0:ℝ)≤n := Nat.cast_nonneg n
  have t : (n:ℝ)^2+n≤2*(n:ℝ)^2 := by nlinarith [mul_nonneg np (show 0≤(n:ℝ)-1 by linarith)]
  have t' := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)^2+n) t 2
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left t' np
    _ ≤ (n:ℝ)^6 := by nlinarith only [mul_le_mul_of_nonneg_right size (pow_nonneg np 5)]
    _ ≤ _ := bound

/-- All exceptional scans over b children are paid for by the stated ε. -/
theorem union_eventually {q : ℝ} (ql : q≤1) :
    ∀ᶠ n : ℕ in atTop,∀b s : ℕ,b≤n →
    (b:ℝ)*exp ((n:ℝ)^(3/4:ℝ))*((n:ℝ)^2+n)^2*(1-q)^((s:ℝ)/2)≤Scalar.error q n s := by
  filter_upwards [polynomial_cost] with n cost
  intro b s bn
  have size := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bn : (b:ℝ)≤n)
    (sq_nonneg ((n:ℝ)^2+n))).trans cost
  unfold Scalar.error
  rw [two_mul,exp_add]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (sub_nonneg.mpr ql) _)
  calc
    _ = exp ((n:ℝ)^(3/4:ℝ))*((b:ℝ)*((n:ℝ)^2+n)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left size (exp_pos _).le

/-- For half of the unused vertices, the union bound over the entire
family tends below one, as required to choose the base completion. -/
theorem base_eventually {q : ℝ} (qp : 0<q) (ql : q<1) :
    ∀ᶠ n : ℕ in atTop,
    exp ((n:ℝ)^(3/4:ℝ))*((n:ℝ)^2+n)^2*(1-q)^((((n-1)/2:ℕ):ℝ)/2)<1 := by
  filter_upwards [union_eventually ql.le,Scalar.powers (by norm_num : (3/4:ℝ)<1) (32/q),
    eventually_ge_atTop (8:ℕ)] with n upper rate big
  let s := (n-1)/2
  have union := upper 1 s (show 1≤n by omega)
  rw [Nat.cast_one,one_mul] at union
  refine union.trans_lt ((Scalar.error_exp qp ql n s).trans_lt ?_)
  rw [exp_lt_one_iff]
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rpos := rpow_pos_of_pos npos (3/4:ℝ)
  rw [rpow_one] at rate
  have mul := mul_le_mul_of_nonneg_left rate qp.le
  have clear : q*(32/q)=32 := by field_simp
  rw [←mul_assoc,clear] at mul
  have small : (n:ℝ)≤4*(s:ℝ) := by exact_mod_cast (show n≤4*s by dsimp [s]; omega)
  nlinarith only [mul,mul_le_mul_of_nonneg_left small qp.le,rpos]

end
end NearlyEven.Sizes
