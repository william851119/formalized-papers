import ColorfulKK.ProjectiveGap

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Finset Real Triangle Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def stabilityThreshold (r : ℕ) : ℝ := 1/(10^24*(r:ℝ)^16)

theorem stabilityThreshold_range (hr : 3≤r) : 0 < stabilityThreshold r ∧ stabilityThreshold r ≤ 1 := by
  have c : (3:ℝ)≤r := by exact_mod_cast hr
  have power : 1 ≤ (r:ℝ)^16 := one_le_pow₀ (by linarith)
  unfold stabilityThreshold
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

/-- Entropy in the source is measured in bits. -/
def bitDeficit (P : Law (G.Sample 3)) :=
  3*bits (push P (G.pair 0 1)) + logb 2 (((r:ℝ)-2)/r) - 2*bits P

theorem bitDeficit_nats (P : Law (G.Sample 3)) :
    bitDeficit G P * log 2 = slack G P := by
  unfold bitDeficit slack bits logb
  field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem affineApproximation_of_bit_gap (P : Law (G.Sample 3)) (hr : 3≤r) (sym : G.Symmetric P)
    (approx : Scale r (slack G P) → AffineApproximation G P (slack G P))
    {ε : ℝ} (deficit : bitDeficit G P = ε) (small : ε < stabilityThreshold r) :
    AffineApproximation G P ε := by
  have nats := bitDeficit_nats G P
  rw [deficit] at nats
  have nonneg : 0≤ε := by
    rw [←deficit,bitDeficit]; linarith [theorem1_3 G hr P sym]
  have low : 0≤slack G P := by rw [←nats]; exact mul_nonneg nonneg (log_pos (by norm_num)).le
  have le : slack G P ≤ ε := by
    rw [←nats]; nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) nonneg]
  exact affineApproximation_mono G P (approx (Scale.from_slack hr low (le.trans small.le))) le

theorem projective_gap_of_uniform_stability (hr : 3≤r)
    (stability : ∀ ne : Nonempty (G.Sample 3), let P := Ordered.law ne
      Scale r (slack G P) → AffineApproximation G P (slack G P))
    (absent : ¬∃ (X : Type) (_ : Fintype X), Nonempty (ProjectiveIncidence X (r-1))) :
    ((G.cliques 3).card:ℝ) ≤ (sqrt (2*((r:ℝ)-2)/(9*r))-stabilityThreshold r/16)*
      ((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  obtain ⟨pos,small⟩ := stabilityThreshold_range hr
  apply count_of_uniform_gap G hr pos.le small
  intro ne
  by_contra! low
  have nonneg : 0 ≤ slack G (Ordered.law ne) := by
    unfold slack
    linarith [theorem1_3_nats G hr (Ordered.law ne) (G.uniform_symmetric ne)]
  exact absent (projective_of_approximation G _ (stability ne (Scale.from_slack hr nonneg low.le)))

end
end ColorfulKK
