import EmptyBoxes.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

namespace EmptyBoxes
open Filter Set
open scoped Topology
noncomputable section

theorem dispersion_nonneg {d : ℕ} (P : Finset (Point d)) : 0≤dispersion P := by
  apply Real.sSup_nonneg
  rintro v ⟨b,h,_,rfl⟩
  exact (b.volume_pos h).le

theorem minDispersion_nonneg (d n : ℕ) : 0≤minDispersion d n := by
  apply Real.sInf_nonneg
  rintro v ⟨P,_,_,rfl⟩
  exact dispersion_nonneg P

/-- The constant from the introduction, expressed by the supremum
in the slab argument proving the existence of the limit. -/
def asymptoticDispersion (d : ℕ) : ℝ :=
  sSup (range (fun n : ℕ => ((n:ℝ)+1)*minDispersion d n))

/-- Existence of the dispersion limit from the finite slab inequality.
The upper bound is supplied by a construction in the fixed dimension. -/
theorem limit_from_slabs {d : ℕ}
    (transfer : ∀ (b n k : ℕ), 0<k → n<k*(b+1) →
       minDispersion d b ≤ (k:ℝ)*minDispersion d n)
    (bounded : BddAbove (range (fun n : ℕ => ((n:ℝ)+1)*minDispersion d n))) :
    Tendsto (fun n : ℕ => (n:ℝ)*minDispersion d n) atTop (𝓝 (asymptoticDispersion d)) := by
  let u := minDispersion d
  let C := asymptoticDispersion d
  have ub (n : ℕ) : ((n:ℝ)+1)*u n≤C := le_csSup bounded (mem_range_self n)
  have small : Tendsto u atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun n => minDispersion_nonneg d n) (fun n =>
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using ub n)) hi
  have lower (b n : ℕ) : ((b:ℝ)+1)*u b - b*u n ≤ ((n:ℝ)+1)*u n := by
    let k := n/(b+1)+1
    have kp : 0<k := Nat.succ_pos _
    have upper : n<k*(b+1) := by
      rw [Nat.mul_comm k]
      exact Nat.lt_mul_div_succ n (Nat.succ_pos b)
    have lower : k*(b+1)≤n+b+1 := by
      dsimp [k]
      rw [Nat.add_mul,one_mul]
      have hh := Nat.div_mul_le_self n (b+1)
      omega
    have ubk : (k:ℝ)*((b:ℝ)+1)≤(n:ℝ)+b+1 := by exact_mod_cast lower
    have cap := mul_le_mul_of_nonneg_left (transfer b n k kp upper) (show (0:ℝ)≤b+1 by positivity)
    change ((b:ℝ)+1)*u b ≤ ((b:ℝ)+1)*((k:ℝ)*u n) at cap
    nlinarith only [cap,mul_le_mul_of_nonneg_right ubk (minDispersion_nonneg d n)]
  have conv : Tendsto (fun n : ℕ => ((n:ℝ)+1)*u n) atTop (𝓝 C) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨_,⟨b,rfl⟩,hb⟩ := exists_lt_of_lt_csSup (range_nonempty _) ha
      have tend : Tendsto (fun n : ℕ => ((b:ℝ)+1)*u b - b*u n) atTop (𝓝 (((b:ℝ)+1)*u b)) := by
        simpa using (tendsto_const_nhds (x:=((b:ℝ)+1)*u b)).sub (small.const_mul (b:ℝ))
      filter_upwards [tend.eventually_const_lt hb] with n hn using hn.trans_le (lower b n)
    · intro a ha
      exact Eventually.of_forall fun n => (ub n).trans_lt ha
  have result := conv.sub small
  simpa only [sub_zero,add_mul,one_mul,add_sub_cancel_right] using result

end
end EmptyBoxes
