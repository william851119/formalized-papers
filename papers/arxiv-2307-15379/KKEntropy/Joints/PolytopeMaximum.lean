import KKEntropy.Joints.Polytope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic

namespace KKEntropy.Joints
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
variable {d : ℕ}

theorem S_mono {β γ : Fin d → ℝ} (h : β≤γ) : S β 1⊆S γ 1 := by
  intro a ha
  refine ⟨ha.1,ha.2.1,fun i => ?_⟩
  have factor : 0≤1-((∑ j, a j)-a i) := by linarith [ha.1 i,ha.2.1]
  linarith only [mul_le_mul_of_nonneg_right (h i) factor,ha.2.2 i]

/-- Upper semicontinuity follows by decreasing the parameters to their limit.
It suffices for choosing a maximum with prescribed arithmetic mean. -/
theorem upperSemicontinuous_volume : UpperSemicontinuous (fun β : Fin d → ℝ => polyVolume β 1) := by
  intro β z hz
  let h (n : ℕ) := 1/((n:ℝ)+1)
  let p (n : ℕ) (i : Fin d) := β i+h n
  have pos (n : ℕ) : 0<h n := by dsimp [h]; positivity
  have converges : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have mono : Antitone (fun n => S (p n) 1) := by
    intro n m hnm
    apply S_mono
    intro i
    have cnm : (n:ℝ)≤m := by exact_mod_cast hnm
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (add_le_add_left cnm 1)) _
  have intersection : (⋂ n, S (p n) 1)=S β 1 := by
    ext x
    rw [mem_iInter]
    refine ⟨fun hx => ⟨(hx 0).1,(hx 0).2.1,fun i => ?_⟩,fun hx n => ?_⟩
    · let t := (∑ j, x j)-x i
      have pconv : Tendsto (fun n => p n i) atTop (𝓝 (β i)) :=
        by simpa [p] using (tendsto_const_nhds (x := β i)).add converges
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.add (pconv.mul_const t)) pconv
        (Eventually.of_forall fun n => (hx n).2.2 i)
    · exact S_mono (fun i => le_add_of_nonneg_right (pos n).le) hx
  have conv := tendsto_measure_iInter_atTop
    (μ := (volume : Measure (Fin d → ℝ))) (fun n => (isClosed_S (p n) 1).measurableSet.nullMeasurableSet)
    mono ⟨0,volume_S_ne_top (p 0) 1⟩
  rw [intersection] at conv
  have realconv : Tendsto (fun n => polyVolume (p n) 1) atTop (𝓝 (polyVolume β 1)) :=
    (ENNReal.continuousAt_toReal (volume_S_ne_top β 1)).tendsto.comp conv
  obtain ⟨n,hn⟩ := (realconv.eventually_lt_const hz).exists
  have neighborhood (i : Fin d) : ∀ᶠ γ : Fin d→ℝ in 𝓝 β, γ i < p n i :=
    (continuous_apply i).continuousAt.tendsto.eventually_lt_const (lt_add_of_pos_right _ (pos n))
  filter_upwards [eventually_all.mpr neighborhood] with γ hγ
  exact (measureReal_mono (S_mono (fun i => (hγ i).le)) (volume_S_ne_top (p n) 1)).trans_lt hn

end
end KKEntropy.Joints
