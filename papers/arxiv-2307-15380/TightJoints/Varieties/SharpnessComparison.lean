import TightJoints.Varieties.SharpnessCount

namespace TightJoints.Extremizer
open SetTheory Projected Multiplicity Varieties Finset Real
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ} {V K : Type*} [Fintype V] [Field K]
    {t : V ↪ K} (N : Nodes t (dimension k m)) (hd : 0<dimension k m)
    (hk : ∀i,k i≤dimension k m)

private theorem dimension_strict (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) (i : Fin r) :
    k i<dimension k m := by
  have slotCount : Fintype.card (Slot m)=order m := by simp [Slot,order,Fintype.card_sigma]
  haveI : Nontrivial (Slot m) := Fintype.one_lt_card_iff_nontrivial.mp (slotCount ▸ large)
  let a : Slot m := ⟨i,⟨0,mp i⟩⟩
  obtain ⟨b,ne⟩ := exists_ne a
  have less := single_le_sum (f:=fun z : Slot m=>k z.1) (fun _ _=>Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ b⟩)
  have positive := kp b.1
  have sum := sum_erase_add (s:=univ) (f:=fun z : Slot m=>k z.1) (mem_univ a)
  have size : (∑z : Slot m,k z.1)=dimension k m := by
    simp [Slot,dimension,Fintype.sum_sigma,Nat.mul_comm]
  rw [size] at sum
  change _+k i=dimension k m at sum
  omega

/-- On the very hyperplane arrangement establishing optimality for ν*,
the unordered-count side of Proposition 6.5 is strictly smaller than
the displayed factorial packing at every d-wise intersection. -/
theorem extremizer_count_strict (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i)
    (T : Faces V (dimension k m)) :
    (((edgesAt (variety N hd hk) color m (point N T.val)).card:ℝ)*
      (∏i,((m i).factorial:ℝ)/(m i:ℝ)^(m i)))^((order m:ℝ)⁻¹) < (dimension k m).factorial := by
  let G := edgesAt (variety N hd hk) color m (point N T.val)
  let s := order m
  let d := dimension k m
  have gapNat := extremizer_ordered_gap N hd hk T.val (mem_powersetCard.mp T.prop).2 (dimension_strict large kp mp)
  have gap : (G.card:ℝ)*(∏i,((m i).factorial:ℝ))<∏i,((m i:ℝ)*(d.factorial:ℝ))^(m i) := by
    exact_mod_cast gapNat
  have prod : 0<∏i,(m i:ℝ)^(m i) := prod_pos fun i _=>pow_pos (Nat.cast_pos.mpr (mp i)) _
  have den : ∏i,((m i:ℝ)*(d.factorial:ℝ))^(m i)=
      (∏i,(m i:ℝ)^(m i))*(d.factorial:ℝ)^s := by
    simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,s,order]
  rw [den,mul_comm (∏i,(m i:ℝ)^(m i))] at gap
  have low := (div_lt_iff₀ prod).mpr gap
  have nn : (0:ℝ)≤G.card*(∏i,((m i).factorial:ℝ))/(∏i,(m i:ℝ)^(m i)) := by positivity
  have up := rpow_lt_rpow nn low (inv_pos.mpr (Nat.cast_pos.mpr (show 0<s by dsimp [s]; omega)))
  rw [pow_rpow_inv_natCast (Nat.cast_nonneg _) (show s≠0 by dsimp [s]; omega)] at up
  simpa only [prod_div_distrib,mul_div_assoc] using up

end
end TightJoints.Extremizer
