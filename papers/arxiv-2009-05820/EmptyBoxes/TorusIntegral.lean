import EmptyBoxes.TorusVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace EmptyBoxes.Arc
open Real Set MeasureTheory
noncomputable section

/-- The mass of the loss of one circular interval under a uniform cut. -/
theorem loss_integral (a : Arc) : (∫ x in (0:ℝ)..1, a.loss x) = (log 2-1)*a.len := by
  let b : Arc := {a with start := 0}
  have translate : (fun x => a.loss (x+a.start)) = b.loss := by
    funext x
    simp [loss,b,retained]
  have same : (∫ x in (0:ℝ)..1, a.loss x) = ∫ x in (0:ℝ)..1, b.loss x := by
    rw [← translate,intervalIntegral.integral_comp_add_right,zero_add,add_comm 1]
    simpa using a.loss_periodic.intervalIntegral_add_eq 0 a.start
  rw [same]
  have pos := a.pos
  have le := a.le_one
  have form (x : ℝ) (x0 : 0 ≤ x) (x1 : x < 1) :
      b.loss x = log (a.retained x) := by
    simp only [loss,b,sub_zero, Int.fract_eq_self.mpr ⟨x0,x1⟩]
    rfl
  have half : (∫ y in (1/2:ℝ)..1, log y) = (log 2-1)/2 := by
    rw [integral_log,Real.log_one,one_div,Real.log_inv]; ring
  have first : (∫ x in (0:ℝ)..a.len/2, b.loss x) = a.len * ((log 2-1)/2) := by
    calc
      _ = ∫ x in (0:ℝ)..a.len/2, log (1-x/a.len) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro x hx
        have h := (div_lt_iff₀ pos).mpr (by linarith [hx.2] : x < (1/2:ℝ)*a.len)
        rw [form x hx.1.le (by linarith [hx.2]),retained,if_pos (by linarith [hx.2]),
          max_eq_right (by linarith)]
      _ = _ := by
        rw [intervalIntegral.integral_comp_div (fun u => log (1-u)) pos.ne',zero_div,
          show a.len/2/a.len=1/2 by field_simp,intervalIntegral.integral_comp_sub_left log 1]
        norm_num [half,smul_eq_mul]
  have second : (∫ x in a.len/2..a.len, b.loss x) = a.len * ((log 2-1)/2) := by
    calc
      _ = ∫ x in a.len/2..a.len, log (x/a.len) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro x hx
        have h := (lt_div_iff₀ pos).mpr (by linarith [hx.1] : (1/2:ℝ)*a.len < x)
        rw [form x (by linarith [hx.1]) (hx.2.trans_le le),retained,if_pos hx.2,
          max_eq_left (by linarith)]
      _ = _ := by
        rw [intervalIntegral.integral_comp_div log pos.ne',show a.len/2/a.len=1/2 by field_simp,
          div_self pos.ne',half, smul_eq_mul]
  have last : (∫ x in a.len..1, b.loss x) = 0 := by
    calc
      _ = ∫ _ in a.len..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le le
        intro x hx
        rw [form x (pos.le.trans hx.1.le) hx.2,retained,if_neg (by linarith [hx.1]), log_one]
      _ = _ := by simp
  rw [←intervalIntegral.integral_add_adjacent_intervals (b.loss_integrable 0 a.len) (b.loss_integrable a.len 1),
    ←intervalIntegral.integral_add_adjacent_intervals (b.loss_integrable 0 (a.len/2))
      (b.loss_integrable (a.len/2) a.len),first,second,last]
  ring

end
end EmptyBoxes.Arc
