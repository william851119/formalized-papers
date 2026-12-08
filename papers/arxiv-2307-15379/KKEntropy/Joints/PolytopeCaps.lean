import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KKEntropy.Joints
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

/-- At total coordinate sum s, the length excluded by one of the two facets.
For b=1 the facet is just s≤u, so the exclusion is empty throughout the slice. -/
def excluded (u b s : ℝ) := max 0 (s-b*u)/(1-b)

def capArea (u b r : ℝ) := (max 0 (r-b*u))^2/(2*(1-b))

theorem integral_excluded {u b r : ℝ} (hu : 0≤u) (hb : 0≤b) (hr : 0≤r) :
    (∫ s in 0..r, excluded u b s)=capArea u b r := by
  let a := b*u
  have ha : 0≤a := mul_nonneg hb hu
  have cont : Continuous (excluded u b) := by unfold excluded; fun_prop
  have vanish (t : ℝ) (ht : t≤a) : excluded u b t=0 := by
    change max 0 (t-a)/(1-b)=0
    rw [max_eq_left (sub_nonpos.mpr ht),zero_div]
  have zero (z : ℝ) (hz : 0≤z) (hza : z≤a) : (∫ s in 0..z, excluded u b s)=0 := by
    calc
      _ = ∫ _ in (0:ℝ)..z, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact vanish s ((uIcc_of_le hz ▸ hs).2.trans hza)
      _ = 0 := by simp
  by_cases h : r≤a
  · rw [zero _ hr h]
    change 0=max 0 (r-a)^2/(2*(1-b))
    rw [max_eq_left (sub_nonpos.mpr h)]
    simp
  · have har := le_of_not_ge h
    rw [←integral_add_adjacent_intervals (cont.intervalIntegrable 0 a) (cont.intervalIntegrable a r),
      zero a ha le_rfl,zero_add]
    have eq : (∫ s in a..r, excluded u b s)=(∫ s in a..r,(s-a)/(1-b)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      simp [excluded,max_eq_right (sub_nonneg.mpr (uIcc_of_le har ▸ hs).1),a]
    rw [eq,intervalIntegral.integral_div,
      intervalIntegral.integral_sub (f := fun s : ℝ => s) (g := fun _ : ℝ => a)
        (continuous_id.intervalIntegrable a r) (continuous_const.intervalIntegrable a r),
      integral_id,intervalIntegral.integral_const]
    change ((r^2-a^2)/2-(r-a)*a)/(1-b)=max 0 (r-a)^2/(2*(1-b))
    rw [max_eq_right (sub_nonneg.mpr har),div_mul_eq_div_div]
    ring

private theorem ratio_add {x y a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (za : a=0 → x=0) (zb : b=0 → y=0) :
    (x+y)^2/(a+b) ≤ x^2/a+y^2/b := by
  rcases ha.eq_or_lt with a0|ap
  · simp [←a0,za a0.symm]
  rcases hb.eq_or_lt with b0|bp
  · simp [←b0,zb b0.symm]
  have ab := add_pos ap bp
  apply (div_le_iff₀ ab).mpr
  have h := sq_nonneg (b*x-a*y)
  calc
    _ ≤ (x^2*b+y^2*a)*(a+b)/(a*b) := by
      apply (le_div_iff₀ (mul_pos ap bp)).mpr
      nlinarith only [h]
    _ = _ := by field_simp

/-- Convexity at the midpoint, including a facet with parameter one. -/
theorem cap_midpoint {u r p q : ℝ} (hr : r≤u) (hp : p≤1) (hq : q≤1) :
    2*capArea u ((p+q)/2) r ≤ capArea u p r+capArea u q r := by
  let x := max 0 (r-p*u)
  let y := max 0 (r-q*u)
  let z := max 0 (r-(p+q)/2*u)
  have zbound : 2*z≤x+y := by
    apply (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp
    apply max_le
    · positivity
    · dsimp only [x,y]
      linarith [le_max_right 0 (r-p*u),le_max_right 0 (r-q*u)]
  have base := ratio_add (x := x) (y := y) (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
    (by intro z; have : p=1 := by linarith
        simp [x,this,max_eq_left (sub_nonpos.mpr hr)])
    (by intro z; have : q=1 := by linarith
        simp [y,this,max_eq_left (sub_nonpos.mpr hr)])
  have lhs : 2*capArea u ((p+q)/2) r=((2*z)^2/((1-p)+(1-q)))/2 := by
    unfold capArea
    change 2*(z^2/(2*(1-(p+q)/2)))=_
    rw [show 2*(1-(p+q)/2)=(1-p)+(1-q) by ring]
    ring
  have combine : (2*z)^2/((1-p)+(1-q))≤(x+y)^2/((1-p)+(1-q)) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact pow_le_pow_left₀ (by dsimp [z]; positivity) zbound _
  rw [lhs]
  calc
    _ ≤ (x^2/(1-p)+y^2/(1-q))/2 := by linarith [combine.trans base]
    _ = _ := by dsimp [x,y,capArea]; simp only [div_mul_eq_div_div]; ring

end
end KKEntropy.Joints
