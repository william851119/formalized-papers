import ColorfulKK.EqualColorShares

namespace ColorfulKK.ColorSizes
open Finset Filter Real
open scoped Classical Topology
noncomputable section

/-- The infimum in the question is attained in its asymptotic sense. -/
theorem least_color_constant {α : Fin 3→ℝ} (h : validShares α) :
    IsLeast {C | AdmissibleColorConstant α C} (bestColorConstant α) := by
  let S : Set ℝ := {C | AdmissibleColorConstant α C}
  have ne : S.Nonempty := ⟨_,sqrt_two_admissible h⟩
  have bounded : BddBelow S := ⟨1,fun _ hc=>one_le_admissible h hc⟩
  refine ⟨?_,fun _ hc=>csInf_le bounded hc⟩
  intro ε ep
  obtain ⟨C,hc,cp⟩ := exists_lt_of_csInf_lt ne (show sInf S<sInf S+ε/2 by linarith)
  have eh : 0<ε/2 := half_pos ep
  filter_upwards [hc (ε/2) eh] with m hm
  intro V _ _ G budget
  have b := hm _ G budget
  have non : 0≤normalization α m := mul_nonneg (sqrt_nonneg _) (rpow_nonneg (Nat.cast_nonneg m) _)
  exact b.trans (mul_le_mul_of_nonneg_right (show C+ε/2≤sInf S+ε by linarith) non)

end
end ColorfulKK.ColorSizes
