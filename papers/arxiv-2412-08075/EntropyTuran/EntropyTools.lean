import EntropyTuran.Mixture
import KKEntropy.EntropyFormulas
import KKEntropy.Disjoint

namespace EntropyTuran
open CliquePowers.Entropy Mixture Finset Real
open scoped Classical
noncomputable section
variable {Ω V W U ι : Type*} [Fintype Ω] [Fintype V] [Fintype W] [Fintype U] [Fintype ι]

alias definition3_1 := KKEntropy.definition2_1
alias definition3_2_average := KKEntropy.definition2_6
alias definition3_2_joint := KKEntropy.conditional_joint_sum
alias proposition3_3 := KKEntropy.proposition2_7_list
alias proposition3_4 := KKEntropy.proposition2_2

/-- Proposition 3.5, with and without conditioning, in bits. -/
theorem proposition3_5 (P : Law Ω) (X : Ω → V) (Y : Ω → W) (Z : Ω → U) :
    bits (push P (fun a => (X a,Y a))) ≤ bits (push P X)+bits (push P Y) ∧
    given P (fun a => (X a,Y a)) Z/log 2 ≤ given P X Z/log 2 + given P Y Z/log 2 := by
  have pos := (log_pos (by norm_num : (1:ℝ)<2)).le
  have pair := KKEntropy.joint_subadditive (push P (fun a => (X a,Y a)))
  rw [push_comp,push_comp] at pair
  change nats (push P (fun a => (X a,Y a))) ≤ nats (push P X)+nats (push P Y) at pair
  exact ⟨by simpa only [bits,add_div] using div_le_div_of_nonneg_right pair pos,
    by simpa only [add_div] using div_le_div_of_nonneg_right (KKEntropy.conditional_subadditive P X Y Z) pos⟩

/-- Proposition 3.6, with the two orders of the conditioning variables identified. -/
theorem proposition3_6 (P : Law Ω) (X : Ω → V) (Y : Ω → W) (Z : Ω → U) :
    given P X Y/log 2 ≤ bits (push P X) ∧
    given P X (fun a => (Y a,Z a))/log 2 ≤ given P X Z/log 2 := by
  have pos := (log_pos (by norm_num : (1:ℝ)<2)).le
  have pair := KKEntropy.joint_subadditive (push P (fun a => (Y a,X a)))
  rw [push_comp,push_comp] at pair
  change nats _ ≤ nats (push P Y)+nats (push P X) at pair
  refine ⟨div_le_div_of_nonneg_right (by unfold given; linarith) pos,?_⟩
  exact div_le_div_of_nonneg_right (KKEntropy.given_finer P X Z (fun a => (Y a,Z a))
    (fun _ _ eq => congrArg Prod.snd eq)) pos

private theorem uniform_support (S : Finset V) (ne : S.Nonempty) : support (uniform S ne) = S := by
  ext v
  rw [mem_support,uniform_mass]
  have pos : (0:ℝ)<S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  by_cases h : v∈S <;> simp [h,pos]

/-- Example 3.10. Applying the mixture inequality to uniform laws on
the given sets gives the paper's double-counting bound. -/
theorem example3_10 [Nonempty ι] {a : ℕ} (ha : 0<a) (S : ι → Finset V)
    (ne : ∀ i, (S i).Nonempty) (overlap : ∀ x, (univ.filter (fun i => x∈S i)).card ≤ a) :
    ∃ w : Law ι, (∑ i, ((S i).card:ℝ)) ≤ a*exp (nats (mixture w (fun i => uniform (S i) (ne i)))) ∧
      a*exp (nats (mixture w (fun i => uniform (S i) (ne i)))) ≤ a*((univ.biUnion S).card:ℝ) := by
  let X (i : ι) := uniform (S i) (ne i)
  have supp (i) : support (X i) = S i := uniform_support ..
  have mem (i) (x) : 0 < (X i).mass x ↔ x∈S i := by rw [←mem_support,supp]
  have power (i) : exp (nats (X i)) = (S i).card := by
    have val := (support_bound (X i)).2.mpr (fun v hv => by
      rw [supp] at hv ⊢; simp [X,uniform_mass,hv])
    rw [val,supp,exp_log (Nat.cast_pos.mpr (card_pos.mpr (ne i)))]
  have cap : overlapAtMost a X := by intro x; simpa only [mem] using overlap x
  obtain ⟨w,_,bound⟩ := lemma3_9 ha X cap
  refine ⟨w,by simpa only [power] using bound,?_⟩
  let Z := mixture w X
  have sub : support Z ⊆ univ.biUnion S := by
    intro x hx
    by_contra outside
    have missing (i) : x∉S i := fun h => outside (mem_biUnion.mpr ⟨i,mem_univ i,h⟩)
    have pos := (mem_support Z x).mp hx
    change 0 < (mixture w X).mass x at pos
    simp [mixture_mass,X,uniform_mass,missing] at pos
  have up := exp_le_exp.mpr (support_bound Z).1
  rw [exp_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty Z)))] at up
  exact mul_le_mul_of_nonneg_left (up.trans (Nat.cast_le.mpr (card_le_card sub))) (Nat.cast_nonneg _)

end
end EntropyTuran
