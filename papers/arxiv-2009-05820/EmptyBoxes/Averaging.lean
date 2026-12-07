import EmptyBoxes.RadialWeight
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace EmptyBoxes
open Set MeasureTheory Finset
open scoped ENNReal

/-- Equation (2). The center can avoid all sample points, so every radial
parameter used by a logarithmic weight is strictly positive. -/
theorem averaging (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (P : Finset (Point d))
    (card : P.card = n) {δ : ℝ} (hδ : 0 < δ) (fits : 2*δ < 1)
    (f : ℝ → ℝ) (meas : Measurable f) (nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (integ : IntegrableOn f (Icc 0 ((n:ℝ)*(2*δ)^d)))
    (off : ∀ r, (n:ℝ)*(2*δ)^d < r → f r = 0) :
    ∃ t : Point d, t ∉ P ∧ (∀ i, δ ≤ t i ∧ t i ≤ 1-δ) ∧
      (∑ p ∈ P, f (radialParameter n (p-t))) ≤
        (∫ r in Icc 0 ((n:ℝ)*(2*δ)^d), f r) / (1-2*δ)^d := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let F (x : Point d) := f (radialParameter n x)
  let g (t : Point d) := ∑ p ∈ P, F (p-t)
  obtain ⟨hF, integralF⟩ := radial_weight_integral hd hn hδ.le f meas integ off
  have evenF (p t : Point d) : F (p-t) = F (t-p) := by
    simp only [F,radialParameter,norm_sub_rev p t]
  have hterm (p : Point d) : Integrable (fun t => F (p-t)) := by
    simp_rw [evenF p]
    exact hF.comp_sub_right p
  have hg : Integrable g := integrable_finsetSum P (fun p _ => hterm p)
  have whole : (∫ t, g t) = ∫ r in Icc 0 ((n:ℝ)*(2*δ)^d), f r := by
    dsimp only [g]
    rw [integral_finsetSum _ (fun p _ => hterm p)]
    have htrans (p : Point d) : (∫ t, F (p-t)) = ∫ x, F x := by
      simp_rw [evenF p]
      exact integral_sub_right_eq_self F p
    simp only [htrans,Finset.sum_const, nsmul_eq_mul,card]
    exact integralF
  let S := Icc (fun _ : Fin d => δ) (fun _ => 1-δ) \ (P : Set (Point d))
  have hside : 0 < 1-2*δ := by linarith
  have mass : volume S = ENNReal.ofReal ((1-2*δ)^d) := by
    rw [show S = _ from rfl, measure_sdiff_null (P.finite_toSet.measure_zero _), Real.volume_Icc_pi]
    simp only [sub_sub,←two_mul,Finset.prod_const,card_univ,Fintype.card_fin]
    exact (ENNReal.ofReal_pow hside.le _).symm
  obtain ⟨t,ht,hmean⟩ := exists_le_setAverage (μ:=volume) (s:=S)
    (by rw [mass]; positivity) (by rw [mass]; exact ENNReal.ofReal_ne_top) hg.integrableOn
  refine ⟨t,ht.2,fun i => ⟨ht.1.1 i,ht.1.2 i⟩,hmean.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,measureReal_def,mass,ENNReal.toReal_ofReal (pow_nonneg hside.le _),
    ←whole,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (Filter.Eventually.of_forall
    (fun t => sum_nonneg fun p _ => nonneg _ (radialParameter_nonneg n (p-t))))) (by positivity)

end EmptyBoxes
