import EntropyTuran.EntropyTools

namespace EdgeInducibility
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {Ω X Y Z I : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]

alias definition2_1 := KKEntropy.definition2_1
alias proposition2_2 := KKEntropy.proposition2_2
alias proposition2_3 := KKEntropy.proposition2_7_list

theorem proposition2_4 (P : Law Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) :
    given P x (fun a => (y a,z a))/log 2 ≤ given P x y/log 2 :=
  div_le_div_of_nonneg_right (KKEntropy.given_finer P x y _ (fun _ _ h => congrArg Prod.fst h))
    (log_pos (by norm_num : (1:ℝ)<2)).le

theorem proposition2_5 (P : Law Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) :
    given P (fun a => (x a,y a)) z/log 2 ≤ given P x z/log 2 + given P y z/log 2 :=
  (EntropyTuran.proposition3_5 P x y z).2

/-- First sample the index with law w, then sample from the selected law. -/
abbrev definition2_6 (w : Law I) (P : I → Law X) : Law X := mixture w P

/-- The selector weights may be chosen proportional to the entropy powers. -/
theorem proposition2_7 [Nonempty I] (P : I → Law X)
    (disj : Pairwise fun i j => Disjoint (support (P i)) (support (P j))) :
    ∃ w : Law I, ∑ i,(2:ℝ)^bits (P i) ≤ (2:ℝ)^bits (mixture w P) := by
  have cap : overlapAtMost 1 P := by
    intro x
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact Finset.disjoint_left.mp (disj ne)
      ((mem_support ..).mpr (mem_filter.mp hi).2) ((mem_support ..).mpr (mem_filter.mp hj).2)
  obtain ⟨w,bound⟩ := lemma3_9_bits (by decide : 0<1) P cap
  exact ⟨w,by simpa using bound⟩

end
end EdgeInducibility
