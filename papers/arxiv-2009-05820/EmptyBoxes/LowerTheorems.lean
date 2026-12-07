import EmptyBoxes.WeightedBox
import EmptyBoxes.LowerConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace EmptyBoxes
open Real Filter
open scoped Topology
noncomputable section

/-- Theorem 1. The lower bound holds for every positive sample size
and dimension, including the range in which its right-hand side is negative. -/
theorem theorem1 {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    (2*d)/(exp 1*n)*(1-4*(d:ℝ)*(n:ℝ)^(-1/(d:ℝ))) ≤ minDispersion d n := by
  let y := (n:ℝ)^(-1/(d:ℝ))
  let R := (2:ℝ)*d
  let w := side d n R
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have rp : 0<R := mul_pos (by norm_num) dp
  have yp : 0≤y := (rpow_pos_of_pos np _).le
  change R/(exp 1*n)*(1-4*(d:ℝ)*y) ≤ _
  by_cases small : 4*(d:ℝ)*y<1
  · have sw : w≤2*y := side_le hd hn
    have fits : w<1 := by
      have one : (1:ℝ)≤d := by exact_mod_cast hd
      nlinarith only [mul_le_mul_of_nonneg_right one yp,sw,small]
    have nonzero := (sub_pos.mpr fits).ne'
    have simplify : -((R-0)/(1-w)^d)/(2*d) = -(1/(1-w)^d) := by
      dsimp [R]
      simp only [sub_zero]
      field_simp [nonzero]
    have bound := weight_side_bound hd hn (T:=0) (R:=R) le_rfl rp fits (Or.inl rfl)
    change R/n*exp (-((R-0)/(1-w)^d)/(2*d)) ≤ _ at bound
    rw [simplify] at bound
    refine le_trans ?_ bound
    calc _ = R/n*((1-4*(d:ℝ)*y)/exp 1) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (simple_weight_constant (side_pos hn rp).le yp sw small) (div_nonneg rp.le np.le)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (minDispersion_nonneg d n)

theorem side_tendsto_zero {d : ℕ} (hd : 0<d) (R : ℝ) :
    Tendsto (fun n : ℕ => side d n R) atTop (𝓝 0) := by
  have e : (0:ℝ)<1/(d:ℝ) := div_pos one_pos (by exact_mod_cast hd)
  have h : Tendsto (fun n : ℕ => R/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have cont := Real.continuousAt_rpow_const 0 (1/(d:ℝ)) (Or.inr e.le)
  simpa only [side,Function.comp_def,Real.zero_rpow e.ne'] using cont.tendsto.comp h

/-- Theorem 3 with the limiting characterization of the dispersion
constant given as a separate input, supplied by the slab argument. -/
theorem capped_limit {d : ℕ} (hd : 0<d) {c : ℝ}
    (limit : Tendsto (fun n : ℕ => (n:ℝ)*minDispersion d n) atTop (𝓝 c))
    {T R : ℝ} (tp : 0<T) (tr : T<R) (strict : R-T<log (R/T)) :
    R*exp (-(R-T)/(2*d))≤c := by
  let w := fun n : ℕ => side d n R
  have b : Tendsto (fun n => (1-w n)^d) atTop (𝓝 1) := by
    simpa only [sub_zero,one_pow] using ((tendsto_const_nhds (x:=(1:ℝ))).sub (side_tendsto_zero hd R)).pow d
  have av : Tendsto (fun n => (R-T)/(1-w n)^d) atTop (𝓝 (R-T)) := by
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x:=R-T)).div b one_ne_zero
  have rhs := ((Real.continuous_exp.tendsto _).comp (av.neg.div_const (2*(d:ℝ)))).const_mul R
  apply le_of_tendsto_of_tendsto rhs limit
  filter_upwards [eventually_ge_atTop 1,(side_tendsto_zero hd R).eventually_lt_const (by norm_num : (0:ℝ)<1),
    av.eventually_lt_const strict] with n hn fits cap
  have estimate := weight_side_bound hd hn tp.le tr fits (Or.inr cap)
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have scaled := mul_le_mul_of_nonneg_left estimate np.le
  rw [←mul_assoc,show (n:ℝ)*(R/n)=R by field_simp] at scaled
  exact scaled

end
end EmptyBoxes
