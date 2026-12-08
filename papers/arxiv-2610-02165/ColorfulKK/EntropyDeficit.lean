import ColorfulKK.Mixture
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential

namespace ColorfulKK.Structure
open Real

/-- The two inverse entropy powers and their common normalizer. Here q=r−2. -/
structure Weights (q ε : ℝ) where
  smallPair : ℝ
  single : ℝ
  small_lower : 1/(q*(q+1))≤smallPair
  single_lower : 1/(q+1)≤single
  excess : Real.log ((1+single+smallPair)/((q+1)/q))≤ε

namespace Weights
variable {q ε : ℝ} (w : Weights q ε)

def total := 1+w.single+w.smallPair

theorem reference (hq : 1≤q) : 1+1/(q+1)+1/(q*(q+1))=(q+1)/q := by
  have hp : 0<q := by linarith
  field_simp; ring

theorem difference_bounds (hq : 1≤q) (e0 : 0≤ε) (small : ε≤1/2) :
    w.single-1/(q+1)≤4*ε ∧ w.smallPair-1/(q*(q+1))≤4*ε ∧
    w.total-(q+1)/q≤4*ε := by
  have hp : 0<q := by linarith
  have ref := reference hq
  have baseline : 0<(q+1)/q := by positivity
  have x0 := w.single_lower
  have y0 := w.small_lower
  have tt : 0<w.total := by dsimp [total]; linarith
  have ratio : 0<w.total/((q+1)/q) := div_pos tt baseline
  have high := Real.exp_le_exp.mpr w.excess
  change Real.exp (Real.log (w.total/((q+1)/q)))≤Real.exp ε at high
  rw [Real.exp_log ratio] at high
  have e1 := Real.exp_bound_div_one_sub_of_interval e0 (by linarith : ε<1)
  have exp : Real.exp ε ≤ 1+2*ε := e1.trans ((div_le_iff₀ (by linarith : 0<1-ε)).mpr
    (by nlinarith [mul_nonneg e0 (show 0≤1-2*ε by linarith)]))
  have le := (div_le_iff₀ baseline).mp (high.trans exp)
  have maximum : (q+1)/q≤2 := (div_le_iff₀ hp).mpr (by linarith)
  have limit := mul_le_mul_of_nonneg_left maximum (by positivity : 0≤2*ε)
  change 1+w.single+w.smallPair ≤ _ at le
  dsimp [total]
  constructor
  · linarith
  constructor <;> linarith

private theorem log_gap {x x₀ E : ℝ} (base : 0<x₀) (le : x₀≤x) (gap : x-x₀≤E) :
    Real.log x-Real.log x₀≤E/x₀ := by
  rw [←Real.log_div (base.trans_le le).ne' base.ne']
  have bound := Real.log_le_sub_one_of_pos (div_pos (base.trans_le le) base)
  apply bound.trans
  rw [sub_le_iff_le_add,div_le_iff₀ base,add_mul,div_mul_cancel₀ _ base.ne',one_mul]
  linarith

theorem log_errors (hq : 1≤q) (e0 : 0≤ε) (small : ε≤1/2) :
    Real.log w.single+Real.log (q+1)≤4*(q+1)*ε ∧
    Real.log w.smallPair+Real.log (q*(q+1))≤4*q*(q+1)*ε := by
  have hp : 0<q := by linarith
  have bounds := w.difference_bounds hq e0 small
  have a := log_gap (by positivity : 0<1/(q+1)) w.single_lower bounds.1
  have b := log_gap (by positivity : 0<1/(q*(q+1))) w.small_lower bounds.2.1
  rw [one_div,Real.log_inv] at a b
  simp only [sub_neg_eq_add,div_inv_eq_mul] at a b
  constructor <;> linarith

private theorem normalize_gap {X X₀ T T₀ e : ℝ} (sp : 1≤T₀) (tp : T₀≤T)
    (xp : 0≤X₀) (xt : X₀≤T₀) (up : X₀≤X) (gap : X-X₀≤e) (total : T-T₀≤e) :
    |X/T-X₀/T₀|≤e := by
  have base : 0<T₀ := by linarith
  have den : 0<T := base.trans_le tp
  have e0 : 0≤e := by linarith
  have step : X/T-X₀/T ≤ e := by
    rw [←sub_div,div_le_iff₀ den]
    linarith [mul_le_mul_of_nonneg_left (show 1≤T by linarith) e0]
  have other : X₀/T₀-X₀/T ≤ e := by
    have eq : X₀/T₀-X₀/T=(X₀/T₀)*((T-T₀)/T) := by field_simp
    rw [eq]
    apply (mul_le_mul_of_nonneg_right ((div_le_one base).mpr xt) (div_nonneg (sub_nonneg.mpr tp) den.le)).trans
    rw [one_mul,div_le_iff₀ den]
    linarith [mul_le_mul_of_nonneg_left (show 1≤T by linarith) e0]
  apply abs_le.mpr
  have one := div_le_div_of_nonneg_left xp base tp
  have two := div_le_div_of_nonneg_right up den.le
  constructor <;> linarith

theorem probability_bounds (hq : 1≤q) (e0 : 0≤ε) (small : ε≤1/2) :
    |w.smallPair/w.total-1/(q+1)^2|≤4*ε ∧
    |w.single/w.total-q/(q+1)^2|≤4*ε ∧ |1/w.total-q/(q+1)|≤4*ε := by
  have hp : 0<q := by linarith
  have ref := reference hq
  have bounds := w.difference_bounds hq e0 small
  have xx : 0<1/(q+1) := by positivity
  have yy : 0<1/(q*(q+1)) := by positivity
  have tot : (q+1)/q≤w.total := by rw [←ref]; dsimp [total]; linarith [w.small_lower,w.single_lower]
  have sp : 1≤(q+1)/q := by linarith
  have small' := normalize_gap sp tot yy.le (show 1/(q*(q+1))≤(q+1)/q by linarith)
    w.small_lower bounds.2.1 bounds.2.2
  have single' := normalize_gap sp tot xx.le (show 1/(q+1)≤(q+1)/q by linarith)
    w.single_lower bounds.1 bounds.2.2
  have one := normalize_gap sp tot (by norm_num : (0:ℝ)≤1) sp le_rfl (show 1-1≤4*ε by linarith) bounds.2.2
  rw [show 1/(q*(q+1))/((q+1)/q)=1/(q+1)^2 by field_simp] at small'
  rw [show 1/(q+1)/((q+1)/q)=q/(q+1)^2 by field_simp] at single'
  rw [show 1/((q+1)/q)=q/(q+1) by field_simp] at one
  exact ⟨small',single',one⟩

end Weights
end ColorfulKK.Structure
