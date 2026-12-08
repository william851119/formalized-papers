import GraphPolyNormal.SplitCoefficients
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace GraphPolyNormal.Split
open Finset Polynomial Filter Asymptotics
open scoped Topology
noncomputable section

private theorem poisson_factor (k : ℕ) :
    Tendsto (fun m : ℕ=>(m.choose k:ℝ)/((m:ℝ)+1)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have asm : (fun m : ℕ=>(m.choose k:ℝ)/((m:ℝ)+1)^k) ~[atTop]
      (fun m : ℕ=>((m:ℝ)^k/k.factorial)/((m:ℝ)+1)^k) :=
    (isEquivalent_choose k).div IsEquivalent.refl
  apply asm.tendsto_nhds_iff.mpr
  have l := ((tendsto_natCast_div_add_atTop (1:ℝ)).pow k).div_const (k.factorial:ℝ)
  simpa only [one_pow] using l.congr (fun m=>by rw [div_pow]; ring)

private theorem binomial_factor :
    Tendsto (fun m : ℕ=>(1+1/((m:ℝ)+1))^m) atTop (𝓝 (Real.exp 1)) := by
  have l := (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
  have base : Tendsto (fun m : ℕ=>1+1/((m:ℝ)+1)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x:=(1:ℝ)) |>.add (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def] using h
  have h := l.div base one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro m
  change (1+1/((m+1:ℕ):ℝ))^(m+1)/(1+1/((m:ℝ)+1))=(1+1/((m:ℝ)+1))^m
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- The first nonzero complete-graph coefficient is indexed by one.
Subtracting that index shift gives the Poisson(1) mass formula. -/
theorem complete_poisson (k : ℕ) :
    Tendsto (fun b=>mass (row 0 b) (k+1)) atTop (𝓝 (Real.exp (-1)/(k.factorial:ℝ))) := by
  have h := ((poisson_factor k).div binomial_factor (Real.exp_pos 1).ne').comp (tendsto_add_atTop_nat 1)
  have target : 1/(k.factorial:ℝ)/Real.exp 1=Real.exp (-1)/k.factorial := by rw [Real.exp_neg]; ring
  rw [target] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with b bk
  have size : k≤b+1 := by omega
  simp only [Function.comp_apply,Pi.div_apply,mass,complete_row,coeff_X_mul,coeff_X_add_C_pow,eval_mul,
    eval_X,eval_pow,eval_add,eval_C,one_mul,Nat.cast_add,Nat.cast_one]
  have nz : (b:ℝ)+2≠0 := by positivity
  rw [show (b:ℝ)+1+1=b+2 by ring,pow_sub₀ _ nz size]
  rw [show 1+1/((b:ℝ)+2)=(b+3)/(b+2) by field_simp; ring,div_pow,
    show 1+((b:ℝ)+2)=b+3 by ring]
  field_simp

end
end GraphPolyNormal.Split
