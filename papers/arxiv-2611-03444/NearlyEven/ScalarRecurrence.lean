import EvenDegeneracy.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

namespace NearlyEven.Scalar
open Filter Real Finset
open scoped Topology
noncomputable section

def error (q : ℝ) (n s : ℕ) := exp (2*(n:ℝ)^(3/4:ℝ))*(1-q)^((s:ℝ)/2)

/-- The two inequalities and parameter restrictions in Lemma 2.2. -/
def Recurrence (f : ℕ→ℝ) (q : ℝ) : Prop :=
  ∃s₀ : ℕ,∀ {s m b : ℕ},0<s → 0<m → 0<b → s₀≤s → (s:ℝ)≤(m:ℝ)^(4/3:ℝ) →
    f (s+b*m)≤(f m)^b+error q (s+b*m) s ∧
    (1-f m)*(1-error q (s+b*m) s)≤1-f (s+b*m)

def L (n : ℕ) := log (log n)
def R (n : ℕ) := (n:ℝ)/L n
def shrink (n : ℕ) := ⌈(n:ℝ)^(4/5:ℝ)⌉₊
def block (n : ℕ) := ⌈(n:ℝ)^(3/4:ℝ)⌉₊

theorem one_le_L {n : ℕ} (hn : 16≤n) : 1≤L n := by
  have two := log_two_gt_d9
  have sixteen : log (16:ℝ)=4*log 2 := by
    calc log (16:ℝ)=log ((2:ℝ)^4) := by norm_num
         _ = _ := by rw [log_pow]; norm_num
  have hn' : (16:ℝ)≤n := by exact_mod_cast hn
  have ln := log_le_log (by norm_num : (0:ℝ)<16) hn'
  have lower : exp 1≤log n := by linarith [exp_one_lt_d9]
  exact (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) lower)).mpr lower

theorem L_grows : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem error_exp {q : ℝ} (_qp : 0<q) (ql : q<1) (n s : ℕ) :
    error q n s≤exp (2*(n:ℝ)^(3/4:ℝ)-q*s/2) := by
  have lp := log_le_sub_one_of_pos (sub_pos.mpr ql)
  rw [error,rpow_def_of_pos (sub_pos.mpr ql),←exp_add]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right lp (Nat.cast_nonneg s : (0:ℝ)≤s)]

/-- A positive power gap absorbs every fixed factor. -/
theorem powers {u v : ℝ} (gap : u<v) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,C*(n:ℝ)^u≤(n:ℝ)^v := by
  have grow := (EvenDegeneracy.Asymptotics.power_grows (sub_pos.mpr gap)).eventually_ge_atTop C
  filter_upwards [grow,eventually_ge_atTop (1:ℕ)] with n h hn
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  simpa only [←rpow_add pos,sub_add_cancel] using mul_le_mul_of_nonneg_right h (rpow_nonneg pos.le u)

theorem rate_beats_power {u : ℝ} (small : u<1) {C : ℝ} (cp : 0<C) :
    ∀ᶠ n : ℕ in atTop,C*(n:ℝ)^u≤R n := by
  let v := (1-u)/2
  have vp : 0<v := by dsimp [v]; linarith
  have lg := (isLittleO_log_rpow_atTop vp).bound (one_div_pos.mpr cp)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually lg,eventually_ge_atTop 16] with n h hn
  have nn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have np : 0<(n:ℝ) := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg nn),abs_of_nonneg (rpow_nonneg np.le v)] at h
  have lo : L n≤log n := log_le_self (log_nonneg nn)
  rw [R,le_div_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_L hn))]
  have step := mul_le_mul_of_nonneg_left (lo.trans h) (mul_nonneg cp.le (rpow_nonneg np.le u))
  have eq : C*(n:ℝ)^u*(1/C*(n:ℝ)^v)=(n:ℝ)^(u+v) := by rw [rpow_add np]; field_simp
  rw [eq] at step
  exact step.trans (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le nn (show u+v≤1 by dsimp [v]; linarith))

theorem R_grows : Tendsto R atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [rate_beats_power (by norm_num : (0:ℝ)<1) (show 0<max 1 k by positivity)] with n h
  simpa only [rpow_zero,mul_one] using (le_trans (le_max_right 1 k) (by simpa only [rpow_zero,mul_one] using h))

end
end NearlyEven.Scalar
