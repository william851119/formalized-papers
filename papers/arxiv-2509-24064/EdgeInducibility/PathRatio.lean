import EdgeInducibility.EvenPaths
import Mathlib.Analysis.SpecialFunctions.Exp

namespace EdgeInducibility
open Real SimpleGraph

/-- The two displayed bounds on an even path differ by a factor at most e·t. -/
theorem even_path_ratio (t : ℕ) (ht : 2≤t) :
    1/((2:ℝ)^t*((t-1:ℕ):ℝ)^(t-1)) ≤ (Real.exp 1*(t:ℝ))*
      (1/((2:ℝ)^(t-1)*((t:ℝ)^t-t))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have base : (m:ℝ)+1≤Real.exp (1/(m:ℝ))*m := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/(m:ℝ))) mp.le
    calc (m:ℝ)+1=(1/(m:ℝ)+1)*m := by field_simp; ring
         _ ≤ _ := h
  have powers := pow_le_pow_left₀ (show 0≤(m:ℝ)+1 by positivity) base m
  rw [mul_pow,←Real.exp_nat_mul,show (m:ℝ)*(1/m)=1 by field_simp] at powers
  have gap := LocalGraph.powerGap_pos ht
  simp only [Nat.succ_sub_one,Nat.cast_succ] at gap ⊢
  have g : ((m:ℝ)+1)^(m+1)-((m:ℝ)+1) ≤ Real.exp 1*((m:ℝ)+1)*((m:ℝ)^m)*2 := by
    rw [pow_succ]
    have mult := mul_le_mul_of_nonneg_right powers (show 0≤(m:ℝ)+1 by positivity)
    have nn : 0≤Real.exp 1*((m:ℝ)+1)*((m:ℝ)^m) := by positivity
    linarith only [mult,nn,mp]
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (mul_pos (by positivity) gap)).mpr
  calc 1*((2:ℝ)^m*(((m:ℝ)+1)^(m+1)-(m+1))) ≤ (2:ℝ)^m*(Real.exp 1*((m:ℝ)+1)*(m:ℝ)^m*2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left g (by positivity)
       _ = _ := by rw [pow_succ (2:ℝ)]; ring

end EdgeInducibility
