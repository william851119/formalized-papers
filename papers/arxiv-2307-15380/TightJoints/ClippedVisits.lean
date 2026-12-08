import TightJoints.RecordedTests

namespace TightJoints
open Finset KKEntropy.Joints
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P]

/-- At every terminating time the retained orders at a point form exactly the
initial segment ending at the recorded visit count. -/
theorem retained_iff {n : ℕ} {w : P→ℝ} (positive : ∀ p, 0<w p) (o : P→ℕ) (p : P)
    (r : Fin (n+1)) (t : ℕ) : stage w o (p,r)<t ↔ r.val<visits n w o t p := by
  let A := (univ : Finset (Fin (n+1))).filter fun s => stage w o (p,s)<t
  by_cases h : stage w o (p,r)<t
  · refine iff_of_true h ?_
    have sub : Iic r⊆A := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _,((stage_increasing positive o p).monotone (mem_Iic.mp hs)).trans_lt h⟩
    have card := card_le_card sub
    rw [Fin.card_Iic] at card
    exact card
  · refine iff_of_false h (not_lt_of_ge ?_)
    have sub : A⊆Iio r := by
      intro s hs
      apply mem_Iio.mpr
      by_contra! rev
      exact h (((stage_increasing positive o p).monotone rev).trans_lt (mem_filter.mp hs).2)
    change A.card≤r.val
    simpa only [Fin.card_Iio] using card_le_card sub

theorem recorded_clipped {n : ℕ} {w : P→ℝ} (positive : ∀ p, 0<w p) (o : P→ℕ) (a : Event P n) (q : P) :
    let x := (n:ℝ)+priority n (w a.1) a.2.val*w q
    max 0 x ≤ visits n w o (stage w o a) q ∧ (visits n w o (stage w o a) q:ℝ) ≤ max 0 x+1 := by
  let τ := priority n (w a.1) a.2.val
  let x := (n:ℝ)+τ*w q
  have nonpos : τ≤0 := div_nonpos_of_nonpos_of_nonneg
    (by apply sub_nonpos.mpr; exact_mod_cast (show a.2.val≤n by omega)) (positive _).le
  have lower := previous_le_recorded positive o a q
  have le : visits n w o (stage w o a) q ≤ visits n w o (scoreCut n w τ) q := by
    rw [visits_before,visits_at_scoreCut]
    apply card_le_card
    intro s hs
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp hs).2 with h|h
    · exact h.le
    · exact h.1.le
  have hi : (visits n w o (stage w o a) q:ℝ) ≤ visits n w o (scoreCut n w τ) q := by exact_mod_cast le
  rw [visits_cut_exact _ _ _ _ _ (positive q) nonpos] at hi
  constructor
  · apply max_le (Nat.cast_nonneg _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr lower)
  · change (visits n w o (stage w o a) q:ℝ)≤max 0 x+1
    by_cases h : 0≤x
    · rw [if_pos h,Nat.cast_add,Nat.cast_one] at hi
      exact hi.trans (add_le_add_left ((Nat.floor_le h).trans (le_max_right 0 x)) 1)
    · rw [if_neg h,Nat.cast_zero] at hi
      exact hi.trans (by positivity)

/-- The corrected normalized expression has error at most 1/n uniformly in
the event, point, and chosen order for resolving equal scores. -/
theorem normalized_clipped {n : ℕ} (hn : 0<n) {w : P→ℝ} (positive : ∀ p, 0<w p)
    (o : P→ℕ) (a : Event P n) (q : P) :
    |(visits n w o (stage w o a) q:ℝ)/n -
      max 0 (1+((a.2.val:ℝ)/n-1)*w q/w a.1)| ≤ 1/n := by
  let x := (n:ℝ)+priority n (w a.1) a.2.val*w q
  let y := 1+((a.2.val:ℝ)/n-1)*w q/w a.1
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have xy : x=y*n := by
    dsimp [x,y,priority]
    field_simp [(positive _).ne',np.ne']
  have pospart : max 0 x = max 0 y*n := by rw [xy,max_mul_of_nonneg _ _ np.le,zero_mul]
  have ⟨low,high⟩ := recorded_clipped positive o a q
  change max 0 x≤_ at low
  change _≤max 0 x+1 at high
  rw [pospart] at low high
  change |(visits n w o (stage w o a) q:ℝ)/n-max 0 y|≤1/n
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ np).mpr low)),sub_le_iff_le_add,div_le_iff₀ np,
    add_mul,div_mul_cancel₀ _ np.ne']
  linarith

end
end TightJoints
