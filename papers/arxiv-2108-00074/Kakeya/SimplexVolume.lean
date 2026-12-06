import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Euclidean volume of the horizontal simplices in Figure 1. -/

namespace Kakeya
open MeasureTheory Set
open scoped ENNReal Interval
noncomputable section

def positiveSimplex (s : ℕ) (t : ℝ) : Set (Fin s → ℝ) :=
  {x | (∀ i, 0≤x i) ∧ ∑ i, x i < t}

theorem measurable_positiveSimplex (s : ℕ) (t : ℝ) : MeasurableSet (positiveSimplex s t) := by
  change MeasurableSet ({x : Fin s → ℝ | ∀ i, 0≤x i} ∩ {x : Fin s → ℝ | ∑ i, x i < t})
  apply MeasurableSet.inter
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  · exact measurableSet_lt (show Measurable (fun x : Fin s → ℝ => ∑ i, x i) by fun_prop) measurable_const

private theorem integrate_simplex_slice (s : ℕ) (t : ℝ) (ht : 0<t) :
    ∫⁻ y in Ico 0 t, ENNReal.ofReal ((t-y)^s/s.factorial) =
      ENNReal.ofReal (t^(s+1)/(s+1).factorial) := by
  rw [restrict_Ico_eq_restrict_Ioc]
  have hc : Continuous (fun y : ℝ => (t-y)^s/s.factorial) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc, ← intervalIntegral.integral_of_le ht.le]
  · congr 1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun v : ℝ => v^s),
      sub_self,sub_zero,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]
    rw [div_div]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) _) (Nat.cast_nonneg _)

theorem volume_positiveSimplex (s : ℕ) (t : ℝ) (ht : 0<t) :
    volume (positiveSimplex s t) = ENNReal.ofReal (t^s/s.factorial) := by
  induction s generalizing t with
  | zero =>
    have eq : positiveSimplex 0 t = univ := by ext x; simp [positiveSimplex, ht]
    rw [eq, MeasureTheory.volume_pi, Measure.pi_empty_univ]
    simp
  | succ s ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℝ) 0).symm
    have mp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (s+1) => ℝ) 0).symm _
    let S := e ⁻¹' positiveSimplex (s+1) t
    have mS : MeasurableSet S := (measurable_positiveSimplex _ _).preimage e.measurable
    have mem (y : ℝ) (x : Fin s → ℝ) :
        (y,x) ∈ S ↔ 0≤y ∧ (∀ i, 0≤x i) ∧ y + ∑ i, x i < t := by
      change e (y,x) ∈ positiveSimplex _ _ ↔ _
      have cons : e (y,x) = Fin.cons y x := by exact Fin.insertNth_zero' y x
      simp only [cons,
        positiveSimplex, mem_setOf_eq,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ, and_assoc]
    have slice (y : ℝ) : volume (Prod.mk y ⁻¹' S) = (Ico 0 t).indicator
        (fun a : ℝ => ENNReal.ofReal ((t-a)^s/s.factorial)) y := by
      by_cases hy : y ∈ Ico 0 t
      · rw [indicator_of_mem hy]
        have eq : Prod.mk y ⁻¹' S = positiveSimplex s (t-y) := by
          ext x
          simp only [mem_preimage,mem,positiveSimplex,mem_setOf_eq,hy.1,true_and,lt_sub_iff_add_lt']
        rw [eq, ih _ (sub_pos.mpr hy.2)]
      · rw [indicator_of_notMem hy]
        have eq : Prod.mk y ⁻¹' S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨qy,qx,sm⟩ := (mem y x).mp hx
          have nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => qx i)
          exact hy ⟨qy, (le_add_of_nonneg_right nonneg).trans_lt sm⟩
        rw [eq,measure_empty]
    rw [← mp.measure_preimage (measurable_positiveSimplex _ _).nullMeasurableSet]
    change (volume.prod volume) S = _
    rw [Measure.prod_apply mS]
    simp_rw [slice]
    rw [lintegral_indicator measurableSet_Ico, integrate_simplex_slice _ _ ht]

end
end Kakeya
