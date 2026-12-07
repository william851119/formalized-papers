import EmptyBoxes.WeightFunction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace EmptyBoxes
open Real MeasureTheory Set intervalIntegral
noncomputable section

/-- Integrating the capped logarithm on its support gives exactly
R−T, including the uncapped case T=0. -/
theorem logWeight_integral {T R : ℝ} (t0 : 0≤T) (tr : T<R) :
    IntegrableOn (logWeight R T) (Icc 0 R) ∧
    ∫ r in Icc 0 R, logWeight R T r = R-T := by
  have rp := t0.trans_lt tr
  have left (r : ℝ) (hr : r∈Icc 0 T) : logWeight R T r = log (R/T) := by
    simp [logWeight,hr.2.trans tr.le,max_eq_left hr.2]
  have right (r : ℝ) (hr : r∈Ioc T R) : logWeight R T r=log R-log r := by
    simp [logWeight,hr.2,max_eq_right hr.1.le,Real.log_div rp.ne' (t0.trans_lt hr.1).ne']
  have il : IntervalIntegrable (logWeight R T) volume 0 T := by
    apply (intervalIntegrable_congr (g:=fun _ => log (R/T)) ?_).mpr intervalIntegral.intervalIntegrable_const
    rw [uIoc_of_le t0]
    exact fun r hr => left r ⟨hr.1.le,hr.2⟩
  have ir : IntervalIntegrable (logWeight R T) volume T R := by
    have ic : IntervalIntegrable (fun _ : ℝ => log R) volume T R := intervalIntegral.intervalIntegrable_const
    apply (intervalIntegrable_congr (g:=fun r => log R-log r) ?_).mpr
      (ic.sub intervalIntegrable_log')
    rw [uIoc_of_le tr.le]
    exact fun r hr => right r hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le rp.le (by simp)).mp (il.trans ir),?_⟩
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le rp.le,
    ←intervalIntegral.integral_add_adjacent_intervals il ir]
  have l : (∫ r in (0:ℝ)..T, logWeight R T r)=T*log (R/T) := by
    calc _ = ∫ _r in (0:ℝ)..T, log (R/T) := by
           apply intervalIntegral.integral_congr
           rw [uIcc_of_le t0]
           exact fun r hr => left r hr
         _ = _ := by simp
  have r : (∫ x in T..R, logWeight R T x)=(R-T)*log R-(R*log R-T*log T-R+T) := by
    calc _ = ∫ x in T..R, log R-log x := by
           rw [intervalIntegral.integral_of_le tr.le,intervalIntegral.integral_of_le tr.le]
           exact setIntegral_congr_fun measurableSet_Ioc right
         _ = _ := by
           rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_const intervalIntegrable_log',
             integral_log,intervalIntegral.integral_const,smul_eq_mul]
  rw [l,r]
  rcases eq_or_lt_of_le t0 with z|tp
  · subst T
    ring
  · rw [Real.log_div rp.ne' tp.ne']
    ring

end
end EmptyBoxes
