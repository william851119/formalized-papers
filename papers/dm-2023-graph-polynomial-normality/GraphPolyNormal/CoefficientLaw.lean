import GraphPolyNormal.Normal
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace GraphPolyNormal
open Finset Polynomial MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal Classical
noncomputable section

def standardized (P : Polynomial ℝ) (k : ℕ) :=
  ((k:ℝ)-mean P)/Real.sqrt (variance P)

def rowMeasure (P : Polynomial ℝ) : Measure ℝ :=
  ∑ k∈P.support, ENNReal.ofReal (mass P k) • Measure.dirac (standardized P k)

theorem rowMeasure_apply (P : Polynomial ℝ) (s : Set ℝ) :
    rowMeasure P s=∑k∈P.support,if standardized P k∈s then ENNReal.ofReal (mass P k) else 0 := by
  classical
  simp only [rowMeasure,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
  apply sum_congr rfl
  intro k _
  by_cases hit : standardized P k∈s <;> simp [Set.indicator,hit]

def rowLaw (P : Polynomial ℝ) (pos : ∀k,0≤mass P k) (total : ∑k∈P.support,mass P k=1) :
    ProbabilityMeasure ℝ :=
  ⟨rowMeasure P,⟨by
    rw [rowMeasure_apply]
    simp only [mem_univ,if_true]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>pos i),total,ENNReal.ofReal_one]⟩⟩

theorem rowCDF (P : Polynomial ℝ) (pos : ∀k,0≤mass P k) (vp : 0<variance P) (x : ℝ) :
    (rowMeasure P).real (Iic x) = coefficientCDF P (mean P+x*Real.sqrt (variance P)) := by
  rw [measureReal_def,rowMeasure_apply]
  unfold coefficientCDF
  have sp := Real.sqrt_pos.mpr vp
  rw [ENNReal.toReal_sum (fun i _=>by split <;> simp)]
  apply sum_congr rfl
  intro k _
  have eq : standardized P k∈Iic x ↔ (k:ℝ)≤mean P+x*Real.sqrt (variance P) := by
    change ((k:ℝ)-mean P)/Real.sqrt (variance P) ≤ x ↔ _
    rw [div_le_iff₀ sp]
    constructor <;> intro h <;> linarith
  by_cases m : standardized P k∈Iic x
  · simp [m,eq.mp m,ENNReal.toReal_ofReal (pos k)]
  · have off : ¬(k:ℝ)≤mean P+x*Real.sqrt (variance P) := fun h=>m (eq.mpr h)
    simp [m,off]

theorem row_characteristic (P : Polynomial ℝ) (pos : ∀k,0≤mass P k) (t : ℝ) :
    charFun (rowMeasure P) t = ∑k∈P.support,(mass P k:ℂ)*exp (((t*standardized P k:ℝ):ℂ)*I) := by
  rw [charFun_apply_real,rowMeasure,integral_finsetSum_measure]
  · apply sum_congr rfl
    intro k _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (pos k),Complex.real_smul]
    push_cast
    rfl
  · intro k _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

end
end GraphPolyNormal
