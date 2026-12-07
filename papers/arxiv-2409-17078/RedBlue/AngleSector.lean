import RedBlue.Radial
import RedBlue.Basic

namespace RedBlue
open Real ConvexHoles Finset Set
open scoped Classical
noncomputable section

/-- Signed height above the directed ray at angle u, before translation to the apex. -/
def rayHeight (u : ℝ) : Point →ₗ[ℝ] ℝ :=
  cos u • (EuclideanSpace.proj 1).toLinearMap - sin u • (EuclideanSpace.proj 0).toLinearMap

def angleSector (c : Point) (lo hi : ℝ) : Set Point :=
  (rayHeight lo ⁻¹' Ici (rayHeight lo c)) ∩ (rayHeight hi ⁻¹' Iic (rayHeight hi c))

theorem angleSector_convex (c : Point) (lo hi : ℝ) : Convex ℝ (angleSector c lo hi) :=
  ((convex_Ici _).linear_preimage (rayHeight lo)).inter ((convex_Iic _).linear_preimage (rayHeight hi))

theorem apex_mem_angleSector (c : Point) (lo hi : ℝ) : c ∈ angleSector c lo hi := by
  change rayHeight lo c ≤ rayHeight lo c ∧ rayHeight hi c ≤ rayHeight hi c
  exact ⟨le_rfl,le_rfl⟩

private theorem rayHeight_diff (t u : ℝ) (c x : Point) :
    rayHeight u x - rayHeight u c = ‖rayVector c x‖ * sin (cutAngle t c x - u) := by
  change cos u*x 1 - sin u*x 0 - (cos u*c 1 - sin u*c 0) = _
  rw [sin_sub]
  linear_combination cos u * (norm_sin_cut t c x).symm - sin u * (norm_cos_cut t c x).symm

private theorem sin_pair_iff {t a b s : ℝ} (ta : t<a) (bt : b≤t+2*π) (ts : t<s) (st : s≤t+2*π)
    (ab : a<b) (short : b<a+π) :
    0≤sin (s-a) ∧ 0≤sin (b-s) ↔ a≤s ∧ s≤b := by
  have afterPi {x : ℝ} (h : π<x) (h' : x<2*π) : sin x<0 := by
    have := sin_pos_of_pos_of_lt_pi (by linarith : 0<x-π) (by linarith : x-π<π)
    rwa [sin_sub_pi,neg_pos] at this
  constructor
  · intro ⟨one,two⟩
    constructor
    · by_contra! less
      by_cases close : a-s<π
      · exact one.not_gt (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      · exact two.not_gt (afterPi (by linarith) (by linarith))
    · by_contra! more
      by_cases close : s-b<π
      · exact two.not_gt (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      · exact one.not_gt (afterPi (by linarith) (by linarith))
  · rintro ⟨as,sb⟩
    exact ⟨sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith),
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩

theorem mem_angleSector_iff {t a b : ℝ} {c x : Point} (xc : x≠c)
    (tlo : -π≤t) (thi : t≤π) (ta : t<a) (bt : b≤t+2*π) (ab : a<b) (short : b<a+π) :
    x ∈ angleSector c a b ↔ a ≤ cutAngle t c x ∧ cutAngle t c x ≤ b := by
  have pos := norm_pos_iff.mpr (rayVector_ne xc)
  have bounds := cutAngle_bounds tlo thi c x
  have hi := rayHeight_diff t b c x
  rw [←neg_sub b, sin_neg, mul_neg] at hi
  change rayHeight a c ≤ rayHeight a x ∧ rayHeight b x ≤ rayHeight b c ↔ _
  rw [←sub_nonneg (a := rayHeight a x),rayHeight_diff t a c x,mul_nonneg_iff_of_pos_left pos]
  have other : rayHeight b x ≤ rayHeight b c ↔ 0 ≤ sin (b-cutAngle t c x) := by
    rw [←mul_nonneg_iff_of_pos_left pos]
    constructor <;> intro h <;> linarith
  rw [other]
  exact sin_pair_iff ta bt bounds.1 bounds.2 ab short

end
end RedBlue
