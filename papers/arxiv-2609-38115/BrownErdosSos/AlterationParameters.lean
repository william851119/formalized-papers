import BrownErdosSos.AlterationChoice
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace BrownErdosSos.Alteration
noncomputable section

/-- Reserve enough additional t-sets to eliminate all dangerous sets,
with a prescribed loss in the packing ratio. -/
theorem choose_ratio_parameter {e j b η : ℝ} (he : 0≤e) (hj : 0<j) (hb : 0≤b) (loss : 0<η) :
    ∃Λ : ℝ,0<Λ ∧ e/j-η≤e/(j+4*b/Λ) := by
  let Λ := (4*b*e+1)/(η*j^2)
  have num : 0<4*b*e+1 := by nlinarith [mul_nonneg hb he]
  have pos : 0<Λ := div_pos num (mul_pos loss (sq_pos_of_pos hj))
  refine ⟨Λ,pos,?_⟩
  have left : Λ*(η*j^2)=4*b*e+1 := by unfold Λ; field_simp
  have den : 0<j+4*b/Λ := add_pos_of_pos_of_nonneg hj (div_nonneg (mul_nonneg (by norm_num) hb) pos.le)
  apply (le_div_iff₀ den).mpr
  field_simp
  nlinarith [mul_nonneg (mul_nonneg loss.le hj.le) hb]

/-- Choose δ independently of N so that the second-order contribution to
the expected number of conflicts uses at most one eighth of the map count. -/
theorem choose_delta {K Λ : ℝ} (hK : 0≤K) (hΛ : 0<Λ) :
    ∃δ : ℝ,0<δ ∧ δ≤1 ∧ Λ*δ≤1 ∧ K*δ^2≤Λ*δ/8 := by
  let δ := min 1 (min (1/Λ) (Λ/(8*(K+1))))
  have d : 0<δ := lt_min zero_lt_one (lt_min (one_div_pos.mpr hΛ)
    (div_pos hΛ (by linarith)))
  have one : δ≤1 := min_le_left ..
  have dΛ : δ≤1/Λ := (min_le_right ..).trans (min_le_left ..)
  have dk : δ≤Λ/(8*(K+1)) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,d,one,by linarith [(le_div_iff₀ hΛ).mp dΛ],?_⟩
  have h := (le_div_iff₀ (by linarith : 0<8*(K+1))).mp dk
  nlinarith [mul_le_mul_of_nonneg_right h d.le,sq_nonneg δ]

/-- One power of N in the denominator absorbs any fixed constant. -/
theorem eventually_eighth {C c : ℝ} (hc : 0<c) (t : ℕ) (ht : 0<t) :
    ∃M : ℕ,∀N≥M,C*(N:ℝ)^(t-1)≤c*(N:ℝ)^t/8 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (8*C/c)
  refine ⟨M,?_⟩
  intro N hN
  have cmp : (M:ℝ)≤N := by exact_mod_cast hN
  have bound := (div_lt_iff₀ hc).mp (hM.trans_le cmp)
  have eq : (N:ℝ)^t=(N:ℝ)^(t-1)*N := by rw [←pow_succ]; congr 1; omega
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_right bound.le (pow_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (t-1))]

theorem mapRate_valid {c δ : ℝ} (hc : 0≤c) (hd : 0<δ) (b s t : ℕ) (fit : t<s) :
    ∃M : ℕ,∀N≥M,0≤mapRate c δ b s t N ∧ mapRate c δ b s t N≤1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (c/δ^b)
  refine ⟨max M 1,?_⟩
  intro N hN
  have one : 1≤N := (le_max_right ..).trans hN
  have one' : (1:ℝ)≤N := by exact_mod_cast one
  have small : (M:ℝ)≤N := by exact_mod_cast ((le_max_left M 1).trans hN)
  have low := (div_le_iff₀ (pow_pos hd b)).mp (hM.le.trans small)
  unfold mapRate
  refine ⟨div_nonneg hc (mul_nonneg (pow_nonneg hd.le _) (pow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  apply (div_le_one (mul_pos (pow_pos hd _) (pow_pos (lt_of_lt_of_le zero_lt_one one') _))).mpr
  rw [mul_comm] at low
  exact low.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one' (Nat.sub_ne_zero_of_lt fit)) (pow_nonneg hd.le _))

end
end BrownErdosSos.Alteration
