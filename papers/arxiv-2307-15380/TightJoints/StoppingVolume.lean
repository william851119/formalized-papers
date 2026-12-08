import TightJoints.ClippedVisits
import KKEntropy.Joints.Normalized
import KKEntropy.Joints.LatticeVolume

namespace TightJoints.Lines
open KKEntropy.Joints Kakeya Finset MeasureTheory Filter Set Metric
open scoped Classical Topology
noncomputable section
variable {d : ℕ}

theorem cutoff_volume (β : Fin d → ℝ) (r : ℝ) :
    Tendsto (fun k : ℕ => polyVolume β (r+1/((k:ℝ)+1))) atTop (𝓝 (polyVolume β r)) := by
  let radius (k : ℕ) := r + 1 / ((k:ℝ)+1)
  let E (k : ℕ) := S β (radius k)
  have converge : Tendsto radius atTop (𝓝 r) := by
    simpa only [radius,add_zero] using (tendsto_const_nhds (x:=r)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have decreasing : Antitone E := by
    intro i j hij a ha
    refine ⟨ha.1, ha.2.1.trans ?_, ha.2.2⟩
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have meet : (⋂ k, E k) = S β r := by
    ext a
    rw [mem_iInter]
    constructor
    · intro all
      exact ⟨(all 0).1,le_of_tendsto_of_tendsto' (b:=atTop) tendsto_const_nhds converge
        (fun k => (all k).2.1), (all 0).2.2⟩
    · intro ha k
      exact ⟨ha.1, ha.2.1.trans (le_add_of_nonneg_right (by positivity)), ha.2.2⟩
  have lim := tendsto_measure_iInter_atTop (μ:=volume)
    (fun k => (isClosed_S β (radius k)).nullMeasurableSet) decreasing ⟨0, volume_S_ne_top β (radius 0)⟩
  rw [meet] at lim
  exact (ENNReal.continuousAt_toReal (volume_S_ne_top β r)).tendsto.comp lim

/-- Upper half of Lemma 3.7, with the paper's polytope at the actual limiting
visit fraction at p, for arbitrary stopping times. -/
theorem lemma3_7_upper {K P L : Type*} [Field K] [Fintype P] (C : Configuration K P L d)
    (z : P → ℝ) (positive : ∀ p, 0 < z p) (o : P → ℕ) (p : P)
    (t : ℕ → ℕ) (r : ℝ)
    (fraction : Tendsto (fun n : ℕ => (visits n z o (t n) p : ℝ) / n) atTop (𝓝 r))
    (ε : ℝ) (ep : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ((recordedTests C n z o p (t n)).card : ℝ) * (1/(n:ℝ))^d ≤ polyVolume (C.beta z p) r + ε := by
  let β := C.beta z p
  obtain ⟨k,hk⟩ := ((cutoff_volume β r).eventually_lt_const
    (lt_add_of_pos_right (polyVolume β r) ep)).exists
  let R := r+1/((k:ℝ)+1)
  have room : r < R := lt_add_of_pos_right _ (by positivity)
  have near := (tendsto_grid_volume (isCompact_S β R)).eventually_lt_const hk
  filter_upwards [near, fraction.eventually_lt_const room, eventually_gt_atTop (0:ℕ)] with n vol cutoff hn
  refine (count_grid_le hn _ (isCompact_S β R) ?_).trans vol.le
  intro a ha
  have full := C.normalized_mem hn z positive p ((recorded_subset C n z positive o p (t n)) ha)
  obtain ⟨_,j,size,stage,_⟩ := mem_filter.mp ha
  have small := (retained_iff positive o p j (t n)).mp stage
  refine ⟨full.1, le_trans ?_ cutoff.le, full.2.2⟩
  rw [←sum_div,←Nat.cast_sum,←Finsupp.degree_eq_sum,←size]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr small.le) (Nat.cast_nonneg n)

end
end TightJoints.Lines
