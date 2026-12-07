import EmptyBoxes.Torus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace EmptyBoxes.Arc
open Finset Real Set MeasureTheory
noncomputable section

private theorem log_half : log (1/2) = -log 2 := by rw [one_div,Real.log_inv]
private def rise (a : Arc) (s : ℝ) := log (max (1/2) (min 1 (s/a.len))) + log 2
private def fall (a : Arc) (s : ℝ) := -log (max (1/2) (1-s/a.len))

private theorem rise_mono (a : Arc) : Monotone a.rise := by
  intro x y h
  unfold rise
  apply add_le_add_left
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..))
    (max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right h a.pos.le)))

private theorem fall_mono (a : Arc) : Monotone a.fall := by
  intro x y h
  apply neg_le_neg
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..))
    (max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right h a.pos.le) _))

private theorem ends (a : Arc) :
    a.rise 0=0 ∧ a.rise 1=log 2 ∧ a.fall 0=0 ∧ a.fall 1=log 2 := by
  have h : 1 ≤ 1/a.len := (le_div_iff₀ a.pos).mpr (by simpa using a.le_one)
  simp only [rise,fall,zero_div,min_eq_right (by norm_num : (0:ℝ)≤1),
    max_eq_left (by norm_num : (0:ℝ)≤1/2),min_eq_left h,
    max_eq_left (show 1-1/a.len ≤ 1/2 by linarith),sub_zero,max_eq_right (by norm_num : (1/2:ℝ)≤1),
    log_half,log_one]
  simp

private theorem diff (a : Arc) (s : ℝ) :
    log (a.retained s) = a.rise s-a.fall s := by
  unfold retained rise fall
  by_cases small : s < a.len
  · have lt : s/a.len < 1 := (div_lt_one a.pos).mpr small
    rw [if_pos small,min_eq_right lt.le]
    by_cases h : s/a.len ≤ 1/2
    · rw [max_eq_right (by linarith : s/a.len ≤ 1-s/a.len),
        max_eq_left h, max_eq_right (by linarith : 1/2 ≤ 1-s/a.len),log_half]; ring
    · rw [max_eq_left (by linarith : 1-s/a.len ≤ s/a.len),
        max_eq_right (le_of_not_ge h),max_eq_left (by linarith : 1-s/a.len≤1/2),log_half]; ring
  · have le : 1 ≤ s/a.len := (le_div_iff₀ a.pos).mpr (by linarith)
    rw [if_neg small,min_eq_left le,max_eq_right (by norm_num : (1/2:ℝ)≤1),
      max_eq_left (by linarith : 1-s/a.len ≤ 1/2),log_half]; ring

/-- A monotone function on one period whose increase is `c` extends
monotonically by adding `c` on each new turn. -/
private def lift (f : ℝ → ℝ) (c x : ℝ) := (⌊x⌋:ℝ)*c + f (Int.fract x)

private theorem lift_mono {f : ℝ → ℝ} {c : ℝ} (mf : Monotone f) (z : f 0=0) (o : f 1=c) :
    Monotone (lift f c) := by
  intro x y h
  have xy := Int.floor_mono h
  by_cases e : ⌊x⌋ = ⌊y⌋
  · simp only [lift,e,add_le_add_iff_left]
    apply mf
    change x-(⌊x⌋:ℝ) ≤ y-(⌊y⌋:ℝ)
    rw [e]; linarith
  · have xy' : (⌊x⌋:ℝ)+1 ≤ (⌊y⌋:ℝ) := by exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
    have c0 : 0 ≤ c := z ▸ o ▸ mf (show (0:ℝ)≤1 by norm_num)
    have h1 := mf (Int.fract_lt_one x).le
    have h0 := mf (Int.fract_nonneg y)
    rw [o] at h1
    rw [z] at h0
    dsimp [lift]
    nlinarith [mul_le_mul_of_nonneg_right xy' c0]

private theorem lift_add_one (f : ℝ → ℝ) (c x : ℝ) : lift f c (x+1) = lift f c x+c := by
  rw [lift,lift,Int.floor_add_one,Int.fract_add_one,Int.cast_add,Int.cast_one]; ring

private def up (a : Arc) (x : ℝ) := lift a.rise (log 2) (x-a.start)
private def down (a : Arc) (x : ℝ) := lift a.fall (log 2) (x-a.start)
private theorem up_mono (a : Arc) : Monotone a.up :=
  (lift_mono a.rise_mono a.ends.1 a.ends.2.1).comp (fun _ _ h => sub_le_sub_right h _)
private theorem down_mono (a : Arc) : Monotone a.down :=
  (lift_mono a.fall_mono a.ends.2.2.1 a.ends.2.2.2).comp (fun _ _ h => sub_le_sub_right h _)

private theorem loss_split (a : Arc) (x : ℝ) : a.loss x = a.up x-a.down x := by
  rw [loss,a.diff]
  unfold up down lift
  ring

private theorem up_step (a : Arc) (x : ℝ) : a.up (x+1)=a.up x+log 2 := by
  rw [up,show x+1-a.start=(x-a.start)+1 by ring,lift_add_one]; rfl
private theorem down_step (a : Arc) (x : ℝ) : a.down (x+1)=a.down x+log 2 := by
  rw [down,show x+1-a.start=(x-a.start)+1 by ring,lift_add_one]; rfl

theorem loss_integrable (a : Arc) (s t : ℝ) : IntervalIntegrable a.loss volume s t := by
  simp_rw [funext a.loss_split]
  exact (a.up_mono.intervalIntegrable).sub (a.down_mono.intervalIntegrable)

theorem loss_periodic (a : Arc) : Function.Periodic a.loss 1 := by
  intro x
  rw [a.loss_split,a.up_step,a.down_step,a.loss_split x]; ring

/-- Bound the variation along any ordered partition of a full turn. -/
theorem variation_le (a : Arc) (x : ℕ → ℝ) (mono : Monotone x) (N : ℕ)
    (period : x N = x 0+1) :
    (∑ j ∈ range N, |a.loss (x (j+1))-a.loss (x j)|) ≤ 2*log 2 := by
  have aux (m : ℕ) : (∑ j ∈ range m, |a.loss (x (j+1))-a.loss (x j)|) ≤
      (a.up (x m)-a.up (x 0))+(a.down (x m)-a.down (x 0)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,a.loss_split (x (m+1)),a.loss_split (x m)]
      have hu := a.up_mono (mono (Nat.le_succ m))
      have hd := a.down_mono (mono (Nat.le_succ m))
      have one : |(a.up (x (m+1))-a.down (x (m+1)))-(a.up (x m)-a.down (x m))| ≤
          (a.up (x (m+1))-a.up (x m))+(a.down (x (m+1))-a.down (x m)) :=
        abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
  simpa [period,a.up_step,a.down_step,two_mul] using aux N

/-- The partition at the arc start, midpoint, and end of the turn attains
the preceding bound on total variation. -/
theorem variation_attained (a : Arc) :
    |a.loss (a.start+a.len/2)-a.loss a.start| +
      |a.loss (a.start+1)-a.loss (a.start+a.len/2)| = 2*log 2 := by
  have z : a.loss a.start = 0 := by
    simp only [loss,sub_self,Int.fract_zero,retained,if_pos a.pos,zero_div,sub_zero,
      max_eq_right zero_le_one,log_one]
  have mid : a.loss (a.start+a.len/2) = -log 2 := by
    have p := a.pos
    have l := a.le_one
    rw [loss,add_sub_cancel_left,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      retained,if_pos (by linarith : a.len/2<a.len),show a.len/2/a.len=1/2 by field_simp]
    norm_num [log_half]
  rw [a.loss_periodic,z,mid]
  simp [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)),two_mul]

/-- Equation (8), obtained from monotone rises on the consecutive grid cells. -/
theorem grid_integral (a : Arc) (d : ℕ) (hd : 0<d) :
    (∫ x in (0:ℝ)..1, a.loss x) - 2*log 2/d ≤
      (∑ j ∈ range d, a.loss (j/d))/d := by
  have dpos : (0:ℝ)<d := by exact_mod_cast hd
  let t (j : ℕ) : ℝ := j/d
  have width (j : ℕ) : t (j+1)-t j = 1/d := by dsimp [t]; push_cast; ring
  have ord (j : ℕ) : t j ≤ t (j+1) := by linarith [width j,one_div_pos.mpr dpos]
  have cell (j : ℕ) : (∫ x in t j..t (j+1), a.loss x) ≤
      (a.loss (t j) + a.up (t (j+1)) - a.up (t j))/d := by
    calc
      _ ≤ ∫ _ in t j..t (j+1), (a.loss (t j) + a.up (t (j+1)) - a.up (t j)) := by
        apply intervalIntegral.integral_mono_on (ord j) (a.loss_integrable ..) intervalIntegrable_const
        intro x hx
        rw [a.loss_split x,a.loss_split (t j)]
        linarith [a.down_mono hx.1,a.up_mono hx.2]
      _ = _ := by rw [intervalIntegral.integral_const,width,smul_eq_mul]; ring
  have Part (m : ℕ) : (∑ j ∈ range m, ∫ x in t j..t (j+1), a.loss x) ≤
      ((∑ j ∈ range m, a.loss (t j))+a.up (t m)-a.up (t 0))/d := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ]
      exact (add_le_add ih (cell m)).trans_eq (by ring)
  have h := Part d
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => a.loss_integrable ..)] at h
  have z : t 0=0 := by simp [t]
  have o : t d=1 := div_self dpos.ne'
  rw [z,o,show (1:ℝ)=0+1 by norm_num,a.up_step] at h
  simp only [zero_add] at h
  apply (le_div_iff₀ dpos).mpr
  have := (le_div_iff₀ dpos).mp h
  have nl := Real.log_nonneg (show (1:ℝ)≤2 by norm_num)
  change _ ≤ ∑ j ∈ range d, a.loss (t j)
  field_simp [dpos.ne']
  linarith

end
end EmptyBoxes.Arc
