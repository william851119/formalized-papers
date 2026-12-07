import ConvexHoles.XingNiederreiter
import ConvexHoles.SequenceBounds
namespace ConvexHoles
noncomputable section

/-- Theorem 1 through the exact digital sequences of Xing and Niederreiter. -/
theorem theorem_one_via_xing_niederreiter (d : ℕ) (hd : 3≤d) :
    guaranteedSize d<2^(7*d) :=
  theorem_one_from_tower Tower.concrete_sequence_bounds hd

/-- The strictly smaller exponent in the paragraph following Theorem 1. -/
theorem refined_holes_via_xing_niederreiter (d : ℕ) (hd : 3≤d) :
    (guaranteedSize d:ℝ)<(2:ℝ)^(7*(d:ℝ)-8*Real.sqrt (((d:ℝ)-2)/3)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have pos : 0<s := by omega
  obtain ⟨t,X,net,quality⟩ := Tower.xing_niederreiter s pos
  have bound := refined_bound_from_sequence pos net quality
  simpa only [Nat.cast_succ,show (s:ℝ)+1-2=(s:ℝ)-1 by ring] using bound

/-- The smaller exponential upper bound in infinitely many dimensions. -/
theorem infinitely_many_holes_via_xing_niederreiter :
    ∀ B : ℕ,∃ d : ℕ,B<d ∧ guaranteedSize d<2^(5*d-4) :=
  infinitely_many_hole_bounds_from_tower Tower.concrete_sequence_bounds

end
end ConvexHoles
