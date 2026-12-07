import ConvexHoles.SignatureTriangles
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace RedBlue
open ConvexHoles Finset Real Set
open scoped Classical
noncomputable section

def rayVector (c x : Space 2) : ℂ := ⟨x 0-c 0, x 1-c 1⟩

def rawAngle (c x : Space 2) : ℝ := (rayVector c x).arg

/-- A cut at angle t writes the directions in the interval (t,t+2π]. -/
def cutAngle (t : ℝ) (c x : Space 2) : ℝ :=
  if rawAngle c x ≤ t then rawAngle c x + 2*π else rawAngle c x

theorem cutAngle_bounds {t : ℝ} (lo : -π≤t) (hi : t≤π) (c x : Space 2) :
    t < cutAngle t c x ∧ cutAngle t c x ≤ t+2*π := by
  have p := Complex.neg_pi_lt_arg (rayVector c x)
  have q := Complex.arg_le_pi (rayVector c x)
  change -π < rawAngle c x at p
  change rawAngle c x ≤ π at q
  unfold cutAngle
  split_ifs <;> constructor <;> linarith

theorem rayVector_ne {c x : Space 2} (h : x≠c) : rayVector c x ≠ 0 := by
  intro v
  have a := congrArg Complex.re v
  have b := congrArg Complex.im v
  change x 0-c 0=0 at a
  change x 1-c 1=0 at b
  apply h
  ext i
  fin_cases i
  · exact sub_eq_zero.mp a
  · exact sub_eq_zero.mp b

theorem norm_cos_cut (t : ℝ) (c x : Space 2) :
    ‖rayVector c x‖ * cos (cutAngle t c x) = x 0-c 0 := by
  unfold cutAngle rawAngle
  split_ifs <;> simp only [cos_add_two_pi,Complex.norm_mul_cos_arg] <;> rfl

theorem norm_sin_cut (t : ℝ) (c x : Space 2) :
    ‖rayVector c x‖ * sin (cutAngle t c x) = x 1-c 1 := by
  unfold cutAngle rawAngle
  split_ifs <;> simp only [sin_add_two_pi,Complex.norm_mul_sin_arg] <;> rfl

theorem det_cutAngle (t : ℝ) (c x y : Space 2) :
    planarOrientation c x y = ‖rayVector c x‖ * ‖rayVector c y‖ *
      sin (cutAngle t c y - cutAngle t c x) := by
  unfold planarOrientation
  rw [← norm_cos_cut t c x, ← norm_sin_cut t c x, ← norm_cos_cut t c y,
    ← norm_sin_cut t c y, sin_sub]
  ring

theorem cutAngle_injOn {S : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition S) (hc : c∈S) (t : ℝ) :
    InjOn (cutAngle t c) ((S.erase c : Finset _) : Set _) := by
  intro x hx y hy eq
  obtain ⟨xc,xs⟩ := mem_erase.mp hx
  obtain ⟨yc,ys⟩ := mem_erase.mp hy
  by_contra ne
  apply orientation_nonzero gp hc xs ys xc.symm yc.symm ne
  rw [det_cutAngle t, eq, sub_self, sin_zero, mul_zero]

theorem det_pos_of_short_angle {c x y : Space 2} {t : ℝ} (xc : x≠c) (yc : y≠c)
    (h : cutAngle t c x < cutAngle t c y) (short : cutAngle t c y < cutAngle t c x + π) :
    0 < planarOrientation c x y := by
  rw [det_cutAngle t]
  exact mul_pos (mul_pos (norm_pos_iff.mpr (rayVector_ne xc)) (norm_pos_iff.mpr (rayVector_ne yc)))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Positive side tests at the two radial edges of a triangle locate an
interior input point strictly between the arguments of its other vertices. -/
theorem between_of_short_triangle {t : ℝ} {c x y z : Space 2}
    (tlo : -π≤t) (thi : t≤π)
    (xy : cutAngle t c x < cutAngle t c y) (short : cutAngle t c y < cutAngle t c x + π)
    (xz : 0<planarOrientation c x z) (zy : 0<planarOrientation c z y) :
    cutAngle t c x < cutAngle t c z ∧ cutAngle t c z < cutAngle t c y := by
  have positive {a b : Space 2} (h : 0 < planarOrientation c a b) :
      0 < sin (cutAngle t c b - cutAngle t c a) := by
    rw [det_cutAngle t] at h
    exact pos_of_mul_pos_right h (by positivity)
  let a := cutAngle t c x
  let b := cutAngle t c y
  let s := cutAngle t c z
  have h₁ : 0 < sin (s-a) := positive xz
  have h₂ : 0 < sin (b-s) := positive zy
  have za := cutAngle_bounds tlo thi c x
  have zb := cutAngle_bounds tlo thi c y
  have zs := cutAngle_bounds tlo thi c z
  change t<a ∧ a≤t+2*π at za
  change t<b ∧ b≤t+2*π at zb
  change t<s ∧ s≤t+2*π at zs
  change a<b at xy
  change b<a+π at short
  have valid (u : ℝ) (h : 0<sin u) (l : -(2*π)<u) (r : u<2*π) :
      (0<u ∧ u<π) ∨ (-(2*π)<u ∧ u < -π) := by
    by_cases z : 0<u
    · left
      refine ⟨z, lt_of_not_ge (fun v => ?_)⟩
      have hn := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0≤u-π) (by linarith : u-π≤π)
      rw [sin_sub_pi] at hn
      linarith
    · right
      exact ⟨l, lt_of_not_ge (fun v => h.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt z) v))⟩
  rcases valid _ h₁ (by linarith [za.2,zs.1]) (by linarith [zs.2,za.1]) with h|h <;>
    rcases valid _ h₂ (by linarith [zs.2,zb.1]) (by linarith [zb.2,zs.1]) with k|k <;>
    change a<s ∧ s<b <;> constructor <;> linarith [h.1,h.2,k.1,k.2]

theorem clean_of_adjacent_angles {S : Finset (Space 2)} {c x y : Space 2} {t : ℝ}
    (gp : GeneralPosition S) (hc : c∈S) (hx : x∈S.erase c) (hy : y∈S.erase c)
    (tlo : -π≤t) (thi : t≤π)
    (xy : cutAngle t c x < cutAngle t c y) (short : cutAngle t c y < cutAngle t c x + π)
    (gap : ∀ z∈S.erase c, cutAngle t c x < cutAngle t c z → ¬ cutAngle t c z < cutAngle t c y) :
    ∀ z∈S, z∈convexHull ℝ ({c,x,y}:Set (Space 2)) → z∈({c,x,y}:Finset (Space 2)) := by
  intro z hz inside
  by_contra out
  have zn : z≠c ∧ z≠x ∧ z≠y := by simpa using out
  have ori := det_pos_of_short_angle (mem_erase.mp hx).1 (mem_erase.mp hy).1 xy short
  have sides := (mem_triangle_iff_sides ori).mp inside
  have xz := orientation_nonzero gp hc (mem_erase.mp hx).2 hz (mem_erase.mp hx).1.symm zn.1.symm zn.2.1.symm
  have zy := orientation_nonzero gp hc hz (mem_erase.mp hy).2 zn.1.symm (mem_erase.mp hy).1.symm zn.2.2
  have last : 0≤planarOrientation c z y := by rw [orientation_cyclic,orientation_cyclic]; exact sides.2.2
  have between := between_of_short_triangle tlo thi xy short
    (lt_of_le_of_ne sides.1 xz.symm) (lt_of_le_of_ne last zy.symm)
  exact gap z (mem_erase.mpr ⟨zn.1,hz⟩) between.1 between.2

end
end RedBlue
