import ColorfulKK.ColorRefinement

namespace ColorfulKK.ColorSizes
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {r : ℕ}

/-- Two slots per edge of each color, one per orientation. -/
abbrev Slot (m : Fin r→ℕ) := (i : Fin r) × Fin (2*m i)

private theorem slot_card (m : Fin r→ℕ) : Fintype.card (Slot m)=2*∑i,m i := by
  rw [Fintype.card_sigma,mul_sum]
  simp

/-- If no color accounts for over a third of the edges, the unconstrained
uniform distribution already satisfies every one-third color constraint.
Thus this optimization attains the original pair entropy bound. -/
theorem balanced_optimizer (m : Fin r→ℕ) (pos : 0<∑i,m i) (small : ∀i,3*m i≤∑j,m j) :
    ∃P : Law (Slot m), nats P=log (2*∑i,m i:ℕ) ∧ (∀i,(push P Sigma.fst).mass i≤1/3) ∧
      ∀Q : Law (Slot m),nats Q≤nats P := by
  let N := ∑i,m i
  have fp : 0<Fintype.card (Slot m) := (slot_card m) ▸ Nat.mul_pos (by decide) pos
  let up : (univ : Finset (Slot m)).Nonempty := card_pos.mp (by simpa only [card_univ] using fp)
  let P := uniform univ up
  have mass (x : Slot m) : P.mass x=(Fintype.card (Slot m):ℝ)⁻¹ := by simp [P]
  have sp : support P=univ := eq_univ_of_forall (fun x=>(mem_support P x).mpr ((mass x) ▸ inv_pos.mpr (Nat.cast_pos.mpr fp)))
  have full : nats P=log (Fintype.card (Slot m)) := by
    have eq := (support_bound P).2
    rw [sp,card_univ] at eq
    exact eq.mpr (fun x _=>mass x)
  refine ⟨P,slot_card m ▸ full,?_,?_⟩
  · intro i
    have num : (push P Sigma.fst).mass i=2*(m i:ℝ)/(Fintype.card (Slot m):ℝ) := by
      simp only [push_mass,Fintype.sum_sigma,mass]
      rw [sum_eq_single i]
      · simp [div_eq_mul_inv]
      · intro j _ off; simp [off]
      · simp
    rw [num,slot_card,Nat.cast_mul,Nat.cast_ofNat,div_le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (Nat.cast_pos.mpr pos)) (by norm_num : (0:ℝ)<3)]
    have h : (3:ℝ)*(m i:ℝ)≤(N:ℝ) := by exact_mod_cast small i
    change 2*(m i:ℝ)*3≤1*(2*(N:ℝ))
    linarith
  · intro Q
    rw [full]
    exact (support_bound Q).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty Q)))
      (by exact_mod_cast card_le_univ (support Q)))

end
end ColorfulKK.ColorSizes
