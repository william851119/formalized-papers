import ConvexHoles.MainBounds
import ConvexHoles.RationalExamples
import ConvexHoles.TowerBounds
import ConvexHoles.EllipticExample
import ConvexHoles.GenusTwoExample

namespace ConvexHoles
open Real
noncomputable section

theorem dimension_three : guaranteedSize 3 ≤ 32 := by
  obtain ⟨X,seq⟩ := rational_zero_sequence 2 (by decide) (by decide)
  exact (bound_from_sequence (by decide) seq).trans (by decide)

theorem dimension_four : guaranteedSize 4 ≤ 240 := by
  obtain ⟨X,seq⟩ := rational_three_sequence
  exact (bound_from_sequence (by decide) seq).trans (by decide)

/-- The dimension-five bound from the (1,4)-sequence and Proposition 4. -/
theorem dimension_five : guaranteedSize 5 ≤ 992 := by
  obtain ⟨X,seq⟩ := elliptic_four_sequence
  exact (bound_from_sequence (by decide) seq).trans (by decide)

theorem dimension_six : guaranteedSize 6 ≤ 8000 := by
  obtain ⟨X,seq⟩ := genus_two_five_sequence
  exact (bound_from_sequence (by decide) seq).trans (by decide)

/-- Proposition 4 in dimension s+1, bounded by a single power of two. -/
theorem exactHoleBound_le_pow (s t : ℕ) :
    exactHoleBound (s+1) t ≤ 2^(2*s+t+1) := by
  have small := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right t s)
  have pos : 0 < 2^t := by positivity
  have diff : 2^(t+s)-2^t+1 ≤ 2^(t+s) := by omega
  calc
    exactHoleBound (s+1) t ≤ 2^(s+1)*2^(t+s) := by
      simpa [exactHoleBound, show t+(s+1)-1=t+s by omega] using
        Nat.mul_le_mul_left (2^(s+1)) diff
    _ = 2^(2*s+t+1) := by rw [←pow_add]; congr 1; omega

/-- The exponent in the paragraph following Theorem 1, from the quality
bound of Theorem 3 and the exact-net construction. -/
theorem refined_bound_from_sequence {s t : ℕ} (hs : 0<s) {X : BinaryExpansion s}
    (seq : ExactSequence X t)
    (quality : (t:ℝ) ≤ 5*s-8*sqrt (((s:ℝ)-1)/3)-3) :
    (guaranteedSize (s+1):ℝ) < (2:ℝ)^(7*((s:ℝ)+1)-8*sqrt (((s:ℝ)-1)/3)) := by
  have bound := (bound_from_sequence hs seq).trans (exactHoleBound_le_pow s t)
  calc
    (guaranteedSize (s+1):ℝ) ≤ (2:ℝ)^(2*s+t+1) := by exact_mod_cast bound
    _ = (2:ℝ)^((2*s+t+1:ℕ):ℝ) := (rpow_natCast ..).symm
    _ < _ := by apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num); push_cast; linarith

theorem theorem_one_from_tower (tower : TowerSequenceBounds) {d : ℕ} (hd : 3≤d) :
    guaranteedSize d < 2^(7*d) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  obtain ⟨t,X,seq,qual⟩ := xing_niederreiter_from_tower tower rational_zero_sequence s (by omega)
  have real_bound : (t:ℝ) ≤ 5*(s:ℝ) := by linarith [sqrt_nonneg (((s:ℝ)-1)/3)]
  have ht : t≤5*s := by exact_mod_cast real_bound
  exact ((bound_from_sequence (by omega) seq).trans (exactHoleBound_le_pow s t)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))

theorem infinitely_many_hole_bounds_from_tower (tower : TowerSequenceBounds) :
    ∀ B : ℕ, ∃ d : ℕ, B<d ∧ guaranteedSize d < 2^(5*d-4) := by
  intro B
  obtain ⟨s,t,X,large,quality,seq⟩ := infinitely_many_from_tower tower B
  refine ⟨s+1,by omega,?_⟩
  exact ((bound_from_sequence (by omega) seq).trans (exactHoleBound_le_pow s t)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))

end
end ConvexHoles
