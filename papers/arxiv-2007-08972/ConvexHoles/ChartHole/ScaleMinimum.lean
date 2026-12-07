import ConvexHoles.HeightSchedule
import Mathlib.Analysis.Convex.Caratheodory

namespace ChartHole
open Finset
open scoped Classical
noncomputable section

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

private theorem affine_relation (s : Finset ι) (v : ι → E)
    (h : ¬AffineIndependent ℝ (fun i : s => v i)) :
    ∃ g : ι → ℝ, (∑ i ∈ s, g i • v i) = 0 ∧ (∑ i ∈ s, g i) = 0 ∧ ∃ i ∈ s, g i ≠ 0 := by
  rw [affineIndependent_iff_of_fintype] at h
  push Not at h
  obtain ⟨w, hw, hvec, j, hj⟩ := h
  rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ hw 0] at hvec
  simp only [weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hvec
  let g (i : ι) := if hi : i ∈ s then w ⟨i, hi⟩ else 0
  refine ⟨g, ?_, ?_, j, j.property, by simpa [g] using hj⟩
  · rw [← sum_attach]
    simpa [g] using hvec
  · rw [← sum_attach]
    simpa [g] using hw

private theorem ascending_relation (s : Finset ι) (v : ι → E) (c : ι → ℝ)
    (h : ¬AffineIndependent ℝ (fun i : s => v i)) :
    ∃ g : ι → ℝ, (∑ i ∈ s, g i • v i) = 0 ∧ (∑ i ∈ s, g i) = 0 ∧
      0 ≤ ∑ i ∈ s, g i * c i ∧ ∃ i ∈ s, 0 < g i := by
  obtain ⟨g, hv, hw, hn⟩ := affine_relation s v h
  by_cases hc : 0 ≤ ∑ i ∈ s, g i * c i
  · exact ⟨g, hv, hw, hc, exists_pos_of_sum_zero_of_exists_nonzero g hw hn⟩
  · let f (i : ι) := -g i
    have hs : (∑ i ∈ s, f i) = 0 := by simp [f, hw]
    refine ⟨f, by simp [f, neg_smul, hv], hs, ?_, exists_pos_of_sum_zero_of_exists_nonzero f hs ?_⟩
    · simpa [f, neg_mul] using le_of_lt (lt_of_not_ge hc)
    · obtain ⟨i, hi, hni⟩ := hn
      exact ⟨i, hi, by simpa [f] using hni⟩

/-- Eliminate a dependent point while weakly decreasing the cost of a convex combination. -/
private theorem eliminate_weight (s : Finset ι) (v : ι → E) (c f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ¬AffineIndependent ℝ (fun i : s => v i)) :
    ∃ i ∈ s, ∃ u : ι → ℝ, (∀ j ∈ s.erase i, 0 ≤ u j) ∧
      (∑ j ∈ s.erase i, u j) = ∑ j ∈ s, f j ∧
      (∑ j ∈ s.erase i, u j • v j) = ∑ j ∈ s, f j • v j ∧
      (∑ j ∈ s.erase i, u j * c j) ≤ ∑ j ∈ s, f j * c j := by
  obtain ⟨g, gv, gs, gc, gp⟩ := ascending_relation s v c h
  let pos := s.filter (fun j => 0 < g j)
  have pne : pos.Nonempty := by obtain ⟨j,hj,hp⟩ := gp; exact ⟨j,mem_filter.mpr ⟨hj,hp⟩⟩
  obtain ⟨i, hi, imin⟩ := pos.exists_min_image (fun j => f j / g j) pne
  obtain ⟨his, hip⟩ := mem_filter.mp hi
  let k := f i / g i
  let u (j : ι) := f j - k * g j
  have kn : 0 ≤ k := div_nonneg (hf i his) hip.le
  have ui : u i = 0 := by simp [u, k, hip.ne']
  refine ⟨i, his, u, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjs := mem_of_mem_erase hj
    apply sub_nonneg.mpr
    by_cases hjp : 0 < g j
    · exact (le_div_iff₀ hjp).mp (imin j (mem_filter.mpr ⟨hjs,hjp⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos kn (le_of_not_gt hjp)).trans (hf j hjs)
  · rw [sum_erase _ ui]
    simp only [u, sum_sub_distrib, ← mul_sum, gs, mul_zero, sub_zero]
  · rw [sum_erase _ (by rw [ui, zero_smul])]
    simp only [u, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, gv, smul_zero, sub_zero]
  · rw [sum_erase _ (by rw [ui, zero_mul])]
    simp only [u, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg kn gc)

/-- Every convex combination has an affinely independent positive support
with the same barycentre and no greater linear cost. -/
theorem minimum_support (s : Finset ι) (v : ι → E) (c f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∃ a ⊆ s, ∃ w : ι → ℝ, (∀ i ∈ a, 0 < w i) ∧ AffineIndependent ℝ (fun i : a => v i) ∧
      (∑ i ∈ a, w i) = ∑ i ∈ s, f i ∧ (∑ i ∈ a, w i • v i) = ∑ i ∈ s, f i • v i ∧
      (∑ i ∈ a, w i * c i) ≤ ∑ i ∈ s, f i * c i := by
  classical
  induction s using Finset.strongInduction generalizing f with
  | H s ih =>
    by_cases ha : AffineIndependent ℝ (fun i : s => v i)
    · by_cases hpos : ∀ i ∈ s, 0 < f i
      · exact ⟨s, Subset.rfl, f, hpos, ha, rfl, rfl, le_rfl⟩
      · push Not at hpos
        obtain ⟨i, hi, hn⟩ := hpos
        have zero := le_antisymm hn (hf i hi)
        obtain ⟨a, asub, w, wp, wa, ws, wv, wc⟩ := ih (s.erase i) (erase_ssubset hi) f
          (fun j hj => hf j (mem_of_mem_erase hj))
        refine ⟨a, asub.trans (erase_subset ..), w, wp, wa, ?_, ?_, ?_⟩
        · simpa [sum_erase _ zero] using ws
        · rwa [sum_erase _ (by rw [zero, zero_smul])] at wv
        · rwa [sum_erase _ (by rw [zero, zero_mul])] at wc
    · obtain ⟨i, hi, u, up, us, uv, uc⟩ := eliminate_weight s v c f hf ha
      obtain ⟨a, asub, w, wp, wa, ws, wv, wc⟩ := ih (s.erase i) (erase_ssubset hi) u up
      exact ⟨a, asub.trans (erase_subset ..), w, wp, wa, ws.trans us, wv.trans uv, wc.trans uc⟩

end
end ChartHole
