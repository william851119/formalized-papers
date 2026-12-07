import RedBlue.Basic

namespace RedBlue
open Finset Set
open scoped Classical
noncomputable section

/-- Each incidence at a red vertex is counted against two red vertices of the triangle. -/
theorem count_at_red_vertices (R B : Finset Point) (p : ℕ)
    (bound : ∀ r ∈ R, p ≤ (incident R B univ r).card) :
    R.card * p ≤ (triangles R B univ).card * 2 := by
  calc R.card * p ≤ ∑ A ∈ triangles R B univ, (R ∩ A).card := le_sum_card_inter bound
       _ = ∑ _A ∈ triangles R B univ, 2 := by
         apply sum_congr rfl
         intro A h
         rw [Finset.inter_comm]
         exact (mem_triangles.mp h).2.2.1
       _ = _ := by simp

/-- Summing the discrepancy guarantee at each blue point of a convex region. -/
theorem count_at_blue_vertices (R B : Finset Point) (C : Set Point)
    (bound : ∀ b ∈ inRegion B C,
      (inRegion R C).card - (inRegion B C).card ≤ (incident R B C b).card) :
    ((inRegion B C).card : ℤ) * discrepancy R B C ≤ (triangles R B C).card := by
  have sumBound := le_sum_card_inter bound
  have ones : ∑ A ∈ triangles R B C, (inRegion B C ∩ A).card = (triangles R B C).card := by
    rw [card_eq_sum_ones (triangles R B C)]
    apply sum_congr rfl
    intro A ha
    have row := mem_triangles.mp ha
    have eq : inRegion B C ∩ A = A ∩ B := by
      ext x
      simp only [inRegion, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,row.2.1 h.1⟩,h.1⟩⟩
    rw [eq]
    exact row.2.2.2.1
  rw [ones] at sumBound
  unfold discrepancy
  by_cases h : (inRegion B C).card ≤ (inRegion R C).card
  · rw [← Int.natCast_sub h]
    exact_mod_cast sumBound
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h)))) |>.trans (by positivity)

end
end RedBlue
