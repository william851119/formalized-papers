import EmptyBoxes.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace EmptyBoxes
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}

/-- The volume of the centered cube through a point, multiplied by the sample size. -/
noncomputable def radialParameter (n : ℕ) (x : Point d) : ℝ := n * (2*‖x‖)^d

theorem radialParameter_nonneg (n : ℕ) (x : Point d) : 0 ≤ radialParameter n x := by
  unfold radialParameter
  positivity

theorem radialParameter_measurable (n d : ℕ) : Measurable (radialParameter (d:=d) n) := by
  unfold radialParameter
  fun_prop

theorem radialParameter_le_iff (hd : 0 < d) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (x : Point d) : radialParameter n x ≤ n*(2*a)^d ↔ ‖x‖ ≤ a := by
  unfold radialParameter
  rw [mul_le_mul_iff_right₀ (show (0:ℝ)<n by exact_mod_cast hn),
    pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne',mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]

private theorem volume_radial_sublevel (hd : 0 < d) (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    volume ((radialParameter (d:=d) n) ⁻¹' Iic u) = ENNReal.ofReal (u/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let a : ℝ := (u/n)^((d:ℝ)⁻¹)/2
  have ha : 0 ≤ a := div_nonneg (Real.rpow_nonneg (div_nonneg hu hn'.le) _) (by norm_num)
  have vol : (2*a)^d = u/n := by
    change (2*(_/2))^d = _
    rw [show 2*((u/n)^((d:ℝ)⁻¹)/2)=(u/n)^((d:ℝ)⁻¹) by ring]
    exact Real.rpow_inv_natCast_pow (div_nonneg hu hn'.le) hd.ne'
  have scale : (n:ℝ)*(2*a)^d = u := by rw [vol]; field_simp
  have sets : (radialParameter (d:=d) n) ⁻¹' Iic u = Metric.closedBall 0 a := by
    ext x
    change radialParameter n x ≤ u ↔ _
    rw [←scale, radialParameter_le_iff hd hn ha,Metric.mem_closedBall,dist_zero_right]
  rw [sets,Real.volume_pi_closedBall _ ha,Fintype.card_fin,vol]

/-- On a centered cube the radial parameter carries volume to a uniform measure
on the interval of volume parameters, with density (1/n). -/
theorem radialParameter_map (hd : 0 < d) (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume.restrict (Metric.closedBall (0 : Point d) δ)).map (radialParameter n) =
      (ENNReal.ofReal (1/(n:ℝ))) • volume.restrict (Icc 0 ((n:ℝ)*(2*δ)^d)) := by
  let R : ℝ := n*(2*δ)^d
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let B := Metric.closedBall (0 : Point d) δ
  have hB : B = (radialParameter n) ⁻¹' Iic R := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (radialParameter_le_iff hd hn hδ x).symm
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr <| by
    rw [show B = Metric.closedBall (0 : Point d) δ from rfl,Real.volume_pi_closedBall _ hδ]
    exact ENNReal.ofReal_ne_top
  change (volume.restrict B).map _ = _ • volume.restrict (Icc 0 R)
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply (radialParameter_measurable n d) measurableSet_Iic,
    Measure.restrict_apply ((radialParameter_measurable n d) measurableSet_Iic),
    Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,hB,←Set.preimage_inter]
  have left : Iic u ∩ Iic R = Iic (min u R) := by ext; simp
  have right : Iic u ∩ Icc 0 R = Icc 0 (min u R) := by ext; simp [and_left_comm]
  rw [left,right,Real.volume_Icc,sub_zero,smul_eq_mul]
  by_cases hu : 0 ≤ min u R
  · rw [volume_radial_sublevel hd hn hu,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have emp : (radialParameter (d:=d) n) ⁻¹' Iic (min u R) = ∅ := by
      ext x
      exact iff_false_intro fun hx => hu ((radialParameter_nonneg n x).trans hx)
    rw [emp,measure_empty,ENNReal.ofReal_of_nonpos (le_of_not_ge hu),mul_zero]

/-- Radial integration in the sup norm, including weights with an integrable
singularity at the origin. The value assigned at the singular point is immaterial. -/
theorem radial_weight_integral (hd : 0 < d) (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : ℝ → ℝ) (meas : Measurable f)
    (integr : IntegrableOn f (Icc 0 ((n:ℝ)*(2*δ)^d)))
    (off : ∀ r, (n:ℝ)*(2*δ)^d < r → f r = 0) :
    Integrable (fun x : Point d => f (radialParameter n x)) ∧
    (n:ℝ)*(∫ x : Point d, f (radialParameter n x)) =
      ∫ r in Icc 0 ((n:ℝ)*(2*δ)^d), f r := by
  let B := Metric.closedBall (0 : Point d) δ
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hout (x : Point d) (hx : x ∉ B) : f (radialParameter n x) = 0 := by
    apply off
    apply lt_of_not_ge
    intro h
    exact hx (Metric.mem_closedBall.mpr (by simpa using (radialParameter_le_iff hd hn hδ x).mp h))
  have mapEq := radialParameter_map hd hn hδ
  have hi : IntegrableOn (fun x : Point d => f (radialParameter n x)) B := by
    change Integrable (f ∘ radialParameter n) (volume.restrict B)
    rw [←integrable_map_measure meas.aestronglyMeasurable (radialParameter_measurable n d).aemeasurable,
      mapEq]
    exact integr.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.integrable_of_forall_notMem_eq_zero hout,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ←integral_map (radialParameter_measurable n d).aemeasurable meas.aestronglyMeasurable,mapEq,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  field_simp

end EmptyBoxes
