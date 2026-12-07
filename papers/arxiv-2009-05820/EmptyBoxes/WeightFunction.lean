import EmptyBoxes.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace EmptyBoxes
open Real MeasureTheory Set
noncomputable section

/-- The two weights of Section 2. Taking T=0 gives the ordinary
logarithmic weight, with a harmless finite value at the origin. -/
def logWeight (R T r : ℝ) : ℝ := if r≤R then log (R/max T r) else 0

theorem logWeight_measurable (R T : ℝ) : Measurable (logWeight R T) :=
  Measurable.ite measurableSet_Iic
    ((measurable_const.div (measurable_const.max measurable_id)).log) measurable_const

theorem logWeight_nonneg {R T : ℝ} (hT : 0≤T) (h : T≤R) (r : ℝ) : 0≤logWeight R T r := by
  by_cases inRange : r≤R
  · rw [logWeight,if_pos inRange]
    rcases eq_or_lt_of_le (hT.trans (le_max_left T r)) with z|positive
    · simp [←z]
    · exact log_nonneg ((one_le_div positive).mpr (max_le h inRange))
  · simp [logWeight,inRange]

end
end EmptyBoxes
