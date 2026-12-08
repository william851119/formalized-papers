import TightJoints.GridPriority
import TightJoints.GridArea
import KKEntropy.Joints.LatticeVolume

namespace TightJoints.Grid
open KKEntropy.Joints Kakeya MeasureTheory Filter Set
open scoped Topology
noncomputable section

def testDensity (n t : ℕ) := ((recordedTests grid n weight tieOrder origin t).card:ℝ)*(1/(n:ℝ))^2
def finalTime (n : ℕ) := (n+1)*Fintype.card Point

theorem fraction_bounds (q : Point) : fraction q∈Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (by linarith [weight_pos q])⟩

theorem fraction_origin : fraction origin=1/10 := by norm_num [fraction,weight,origin]

/-- The cutoff family has all eight required limits. Its origin test density
is eventually zero even though the claimed limiting area is one two-hundredth. -/
theorem lemma3_7_counterexample :
    (∀ n,cutoff n≤finalTime n) ∧ (∀ q, fraction q∈Icc (0:ℝ) 1) ∧
    (∀ q, Tendsto (fun n : ℕ => (visits n weight tieOrder (cutoff n) q:ℝ)/n) atTop (𝓝 (fraction q))) ∧
    Tendsto (fun n => testDensity n (cutoff n)) atTop (𝓝 0) ∧
    polyVolume (grid.beta weight origin) (fraction origin)=1/200 := by
  refine ⟨fun _ => scoreCut_le ..,fraction_bounds,cutoff_fraction,?_,fraction_origin ▸ predicted_small_area⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [testDensity,cutoff_tests_empty n hn]

/-- The quantification over stopping times in the printed statement, specialized
to this one genuine configuration and to its distinguished joint. -/
def PrintedApproximation : Prop := ∀ (t : ℕ→ℕ) (r : Point→ℝ),
  (∀ n, t n≤finalTime n) → (∀ q, r q∈Icc (0:ℝ) 1) →
  (∀ q, Tendsto (fun n : ℕ => (visits n weight tieOrder (t n) q:ℝ)/n) atTop (𝓝 (r q))) →
  Tendsto (fun n => testDensity n (t n)) atTop (𝓝 (polyVolume (grid.beta weight origin) (r origin)))

theorem not_printed_lemma3_7 : ¬PrintedApproximation := by
  intro printed
  obtain ⟨ht,hr,rates,limit,area⟩ := lemma3_7_counterexample
  have eq := tendsto_nhds_unique limit (printed cutoff fraction ht hr rates)
  rw [area] at eq
  norm_num at eq

private def remaining : Set (Fin 2→ℝ) :=
  S (grid.beta weight origin) 1 ∩ {x | 1/6≤∑ i, x i}

private theorem compact_remaining : IsCompact remaining :=
  (isCompact_S ..).inter_right (isClosed_le continuous_const (by fun_prop))

private theorem remaining_gap : volume.real remaining + 1/200 ≤ polyVolume (grid.beta weight origin) 1 := by
  let B := grid.beta weight origin
  let small := S B (1/10)
  have disjoint : Disjoint remaining small := by
    apply Set.disjoint_left.mpr
    intro x hx hs
    have l : (1:ℝ)/6≤∑ i,x i := hx.2
    have u : (∑ i,x i)≤1/10 := hs.2.1
    linarith
  have incl : remaining ∪ small ⊆ S B 1 := by
    rintro x (hx|hx)
    · exact hx.1
    · exact ⟨hx.1,hx.2.1.trans (by norm_num),hx.2.2⟩
  have mono := measureReal_mono (μ := volume) incl (volume_S_ne_top B 1)
  rw [measureReal_union disjoint (isClosed_S B (1/10)).measurableSet compact_remaining.measure_ne_top
    (volume_S_ne_top B (1/10))] at mono
  change volume.real remaining + polyVolume B (1/10) ≤ polyVolume B 1 at mono
  simpa only [B,predicted_small_area] using mono

private theorem normalized_remaining {n t : ℕ} (hn : 0<n) {a : Exponent 2}
    (ha : a∈recordedTests grid n weight tieOrder origin t) : (fun i => (a i:ℝ)/n)∈remaining := by
  refine ⟨grid.normalized_mem hn weight weight_pos origin ((recorded_subset grid n weight weight_pos tieOrder origin t) ha),?_⟩
  change (1:ℝ)/6≤∑ i,(a i:ℝ)/n
  rw [←Finset.sum_div,←Nat.cast_sum,←Finsupp.degree_eq_sum,le_div_iff₀ (Nat.cast_pos.mpr hn)]
  have h : (n:ℝ)≤6*a.degree := by exact_mod_cast test_degree_floor ha
  linarith

/-- Even after every event has been visited, the printed volume overestimates
the normalized number of tests by at least 1/200 in the limit. This applies
to the degree-one instance of the curve statement, Lemma 5.4. -/
theorem full_cutoff_gap {s : ℝ} (lim : Tendsto (fun n => testDensity n (finalTime n)) atTop (𝓝 s)) :
    s+1/200≤polyVolume (grid.beta weight origin) 1 := by
  have le := le_of_tendsto_of_tendsto lim (tendsto_grid_volume compact_remaining) (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact count_grid_le hn _ compact_remaining (fun _ h => normalized_remaining hn h))
  linarith [remaining_gap]

theorem not_printed_full_cutoff :
    ¬Tendsto (fun n => testDensity n (finalTime n)) atTop (𝓝 (polyVolume (grid.beta weight origin) 1)) := by
  intro h
  linarith [full_cutoff_gap h]

end
end TightJoints.Grid
