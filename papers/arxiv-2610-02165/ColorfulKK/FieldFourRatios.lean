import ColorfulKK.FieldFourCount

namespace ColorfulKK.FieldPlane
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

private theorem normalize_four {q m s c : ℕ} (q2 : 2≤q)
    (edges : 2*m=q^2*(q^2-1))
    (four : 24*s=q^2*(q^2-1)*q*(q-1)*c) :
    24*(s:ℝ)/(2*m)^2=(c:ℝ)/((q:ℝ)*(q+1)) := by
  have castE := congrArg (Nat.cast : ℕ→ℝ) edges
  have castS := congrArg (Nat.cast : ℕ→ℝ) four
  have sq : 1≤q^2 := Nat.one_le_pow _ _ (by omega)
  push_cast [Nat.cast_sub sq,Nat.cast_sub (show 1≤q by omega)] at castE castS
  have qReal : 2≤(q:ℝ) := by exact_mod_cast q2
  rw [castS,castE]
  field_simp [show (q:ℝ)≠0 by linarith,show (q:ℝ)^2-1≠0 by nlinarith,
    show (q:ℝ)+1≠0 by linarith]
  ring

/-- Page 39. The plane on the field of order q uses q+1 direction colors.
The displayed ratios count four-sets with all six edge colors distinct. -/
theorem rainbow_four_ratio : let q := Fintype.card K
    24*(((graph K).rainbowCliques 4).card:ℝ)/(2*((graph K).cliques 2).card)^2 =
      (if q%2=0 then ((q:ℝ)-2)*(q-4) else ((q:ℝ)-3)^2)/((q:ℝ)*(q+1)) := by
  dsimp only
  let q := Fintype.card K
  have q2 : 2≤q := Fintype.one_lt_card
  obtain ⟨edges,four⟩ := rainbow_four_counts K
  rw [normalize_four q2 edges four]
  change ((if q%2=0 then (q-2)*(q-4) else (q-3)^2 : ℕ):ℝ)/_ =
    (if q%2=0 then ((q:ℝ)-2)*(q-4) else ((q:ℝ)-3)^2)/((q:ℝ)*(q+1))
  by_cases even : q%2=0
  · simp only [if_pos even]
    by_cases four_le : 4≤q
    · simp only [Nat.cast_mul,Nat.cast_sub q2,Nat.cast_sub four_le,Nat.cast_ofNat]
    · obtain two : q=2 := by omega
      rw [two]
      norm_num
  · have three : 3≤q := by omega
    simp only [if_neg even,Nat.cast_pow,Nat.cast_sub three,Nat.cast_ofNat]

end
end ColorfulKK.FieldPlane
