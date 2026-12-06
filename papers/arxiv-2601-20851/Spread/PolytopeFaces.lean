import Spread.RankVolumes
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The closed faces in the paper's S and T₁ have zero Euclidean volume. -/

namespace Spread
open MeasureTheory Set
open scoped ENNReal
noncomputable section

private def horizontalSum (s : ℕ) : (ℝ × (Fin s → ℝ)) →ₗ[ℝ] ℝ where
  toFun z := ∑ i,z.2 i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum]

private def totalSum (s : ℕ) : (ℝ × (Fin s → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ (Fin s → ℝ) + horizontalSum s

private theorem ae_off_face {s : ℕ} (f : (ℝ × (Fin s → ℝ)) →ₗ[ℝ] ℝ) (c : ℝ)
    (outside : ∃ z, f z≠c) : ∀ᵐ z ∂volume, f z≠c := by
  let A := (affineSpan ℝ ({c}:Set ℝ)).comap f.toAffineMap
  have mem (z) : z ∈ A ↔ f z=c := by simp [A]
  have proper : A≠⊤ := by
    obtain ⟨z,hz⟩ := outside
    intro h
    exact hz ((mem z).mp (h ▸ AffineSubspace.mem_top ..))
  have null := Measure.addHaar_affineSubspace
    ((volume : Measure ℝ).prod (volume : Measure (Fin s → ℝ))) A proper
  rw [ae_iff]
  simpa only [not_not,←mem] using null

/-- The paper's S(u,v) with both upper faces included. -/
def closedTestPolytope (s : ℕ) (u v : ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  {z | 0≤z.1 ∧ (∀ i, 0≤z.2 i) ∧ (∑ i, z.2 i)≤u ∧ z.1+(∑ i, z.2 i)≤v}

/-- The original first summand of T, with its upper face shared with T₂. -/
def closedHighBand₁ (s : ℕ) (u c : ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  {z | 0≤z.1 ∧ (∀ i, 0≤z.2 i) ∧ (∑ i, z.2 i)<1 ∧ u≤z.1+(∑ i,z.2 i) ∧ z.1+(∑ i,z.2 i)≤c}

theorem volume_closedTestPolytope (s : ℕ) {u v : ℝ} (hu : 0<u) (huv : u≤v) :
    volume (closedTestPolytope s u v)=ENNReal.ofReal (testVolume s u v) := by
  apply Eq.trans (measure_congr ?_) (volume_testPolytope s hu huv)
  have hor := ae_off_face (horizontalSum s) u ⟨0,by simpa using hu.ne⟩
  have total := ae_off_face (totalSum s) v ⟨0,by simpa using (lt_of_lt_of_le hu huv).ne⟩
  filter_upwards [hor,total] with z hz ht
  apply propext
  change (∑ i,z.2 i)≠u at hz
  change z.1+(∑ i,z.2 i)≠v at ht
  change (0≤z.1 ∧ (∀ i,0≤z.2 i) ∧ (∑ i,z.2 i)≤u ∧ z.1+(∑ i,z.2 i)≤v) ↔
    ((∀ i,0≤z.2 i) ∧ (∑ i,z.2 i)<u) ∧ 0≤z.1 ∧ z.1<v-(∑ i,z.2 i)
  grind

theorem volume_closedHighBand₁ (s : ℕ) {u c : ℝ} (hu : 1≤u) (huc : u≤c) :
    volume (closedHighBand₁ s u c)=ENNReal.ofReal ((c-u)/s.factorial) := by
  apply Eq.trans (measure_congr ?_) (volume_highBand₁ s huc)
  have total := ae_off_face (totalSum s) c ⟨0,by simpa using (show 0<c by linarith).ne⟩
  filter_upwards [total] with z hz
  apply propext
  change z.1+(∑ i,z.2 i)≠c at hz
  change (0≤z.1 ∧ (∀ i,0≤z.2 i) ∧ (∑ i,z.2 i)<1 ∧ u≤z.1+(∑ i,z.2 i) ∧ z.1+(∑ i,z.2 i)≤c) ↔
    ((∀ i,0≤z.2 i) ∧ (∑ i,z.2 i)<1) ∧ u-(∑ i,z.2 i)≤z.1 ∧ z.1<c-(∑ i,z.2 i)
  grind

end
end Spread
