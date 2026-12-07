import ConvexHoles.ExtremalBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs

namespace ConvexHoles
open Real Filter Asymptotics
open scoped Topology
noncomputable section

theorem third_error_bound {d T : ℕ} (hd : 2≤d) (hT : 0<T)
    (size : (T:ℝ) ≤ 900*d*log (2*(d:ℝ))) :
    almostHoleBound d T (1/3) ≤ 4200*((4:ℝ)^d*d*log d) := by
  have d2 : (2:ℝ)≤d := by exact_mod_cast hd
  have pos : 0<(d:ℝ) := by linarith
  have t1 : (1:ℝ)≤T := by exact_mod_cast hT
  have dt : (1:ℝ) ≤ 2^d*(T:ℝ) := by
    simpa using mul_le_mul (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=d)) t1 (by norm_num) (by positivity)
  have power : (2:ℝ)^(d-1) ≤ 2^d := pow_le_pow_right₀ (by norm_num) (by omega)
  have weaken := mul_le_mul_of_nonneg_right power (by positivity : (0:ℝ) ≤ (1+1/3)*(T:ℝ))
  have inside : (2:ℝ)^(d-1)*((1+1/3)*(T:ℝ))-(1-1/3)*T+1 ≤
      2^d*((7/3)*(T:ℝ)) := by nlinarith only [weaken,dt,t1]
  have dbl : log (2*(d:ℝ))≤2*log d := by
    rw [log_mul (by norm_num) pos.ne']
    linarith [log_le_log (by norm_num) d2]
  have factor := mul_le_mul_of_nonneg_left dbl (by positivity : (0:ℝ)≤900*(d:ℝ))
  have less : (T:ℝ) ≤ 1800*d*log d := by linarith
  have four : (4:ℝ)^d=(2:ℝ)^d*2^d := by rw [←mul_pow]; norm_num
  unfold almostHoleBound
  calc _ ≤ (2:ℝ)^d*(2^d*((7/3)*(T:ℝ))) := mul_le_mul_of_nonneg_left inside (by positivity)
       _ = (4:ℝ)^d*(7/3)*(T:ℝ) := by rw [four]; ring
       _ ≤ (4:ℝ)^d*(7/3)*(1800*d*log d) := mul_le_mul_of_nonneg_left less (by positivity)
       _ = _ := by ring

/-- The extremal definition needs arbitrarily large cardinalities. The net
construction gives T·2^n points at a fixed positive T for every level n. -/
theorem guaranteedSize_from_net_family {d T : ℕ} (hT : 0<T) {K : ℝ} (hK : 0≤K)
    (sets : ∀ n : ℕ, ∃ V : Finset (Space d), V.card=2^n*T ∧ GeneralPosition V ∧ BoundedHoles V K) :
    (guaranteedSize d:ℝ) ≤ K := by
  apply guaranteedSize_le_of_sets hK
  intro N
  obtain ⟨V,size,gp,holes⟩ := sets N
  refine ⟨V,?_,gp,holes⟩
  rw [size]
  exact (show N<2^N from Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hT)

theorem asymptotic_holes (h : ∀ d : ℕ, 2≤d → (guaranteedSize d:ℝ) ≤ 4200*((4:ℝ)^d*d*log d)) :
    (fun d : ℕ => (guaranteedSize d:ℝ)) =O[atTop] (fun d : ℕ => (4:ℝ)^d*d*log d) := by
  apply Asymptotics.IsBigO.of_bound 4200
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (log_nonneg d1))]
  exact h d hd

end
end ConvexHoles
