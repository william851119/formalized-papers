import KKEntropy.Joints.Polytope
import Mathlib.Analysis.MeanInequalities

namespace KKEntropy.Joints
open Finset Set MeasureTheory Real
open scoped Classical
noncomputable section
variable {d : ℕ}

theorem polyVolume_weighted_box (hd : 0<d) (w β : Fin d→ℝ) (nn : ∀i,0≤w i) {t : ℝ}
    (tn : 0≤t) (row : ∑ i,w i*β i=t) : (∏ i,w i)*polyVolume β 1 ≤ (t/d)^d := by
  classical
  by_cases neg : ∃ i, β i≤0
  · obtain ⟨i,hi⟩ := neg
    rw [polyVolume_zero_of_nonpos hi,mul_zero]
    positivity
  push Not at neg
  have subset : S β 1⊆Icc 0 β := by
    intro a ha
    refine ⟨ha.1,fun i => ?_⟩
    have lower := single_le_sum (fun j _ => ha.1 j) (mem_univ i)
    have tail := mul_nonneg (neg i).le (sub_nonneg.mpr lower)
    linarith only [tail,ha.2.2 i]
  have vol : polyVolume β 1 ≤ ∏ i,β i := by
    apply (measureReal_mono (μ:=volume) subset isCompact_Icc.measure_ne_top).trans_eq
    simp [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod,fun i => (neg i).le]
  have nonneg (i : Fin d) : 0≤w i*β i := mul_nonneg (nn i) (neg i).le
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have am := Real.geom_mean_le_arith_mean univ (fun _ : Fin d => (1:ℝ)) (fun i => w i*β i)
    (by simp) (by simpa) (fun i _ => nonneg i)
  simp only [rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul,row] at am
  have p0 := prod_nonneg (s:=univ) (fun i _ => nonneg i)
  have h := pow_le_pow_left₀ (rpow_nonneg p0 _) am d
  rw [rpow_inv_natCast_pow p0 hd.ne',prod_mul_distrib] at h
  exact (mul_le_mul_of_nonneg_left vol (prod_nonneg fun i _ => nn i)).trans h

end
end KKEntropy.Joints
