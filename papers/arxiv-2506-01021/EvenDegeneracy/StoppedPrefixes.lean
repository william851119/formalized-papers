import EvenDegeneracy.PrefixTail
import EvenDegeneracy.Random.Failure

namespace EvenDegeneracy.Concentration
open Finset Real Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω Z : Type*} [Fintype Ω] [Fintype Z]

/-- The full transcript determines the preceding parity word. A failed
round may discard a continuation. Summation over all transcripts therefore
gives an upper bound on the mass of each extended parity word. -/
theorem stopped_word_step (P : Law Ω) {k : ℕ} (Γ : Ω → Z)
    (word : Z → Option (Fin k → Bit)) (next : Ω → Option (Fin (k+1) → Bit))
    (bit : Ω → Bit) {b : ℝ} (nonneg : 0≤b)
    (extendsWord : ∀ o x, next o=some x → word (Γ o)=some (fun i => x i.castSucc) ∧ bit o=x (Fin.last k))
    (unbiased : ∀ z, word z ≠ none → ∀ h : 0<prob P (fun o => Γ o=z), ∀ d,
      prob (condition P (fun o => Γ o=z) h) (fun o => bit o=d)≤b) (x : Fin (k+1) → Bit) :
    prob P (fun o => next o=some x) ≤ b * prob P (fun o => word (Γ o)=some (fun i => x i.castSucc)) := by
  rw [prob_sum_fibers P Γ,prob_sum_fibers P Γ (fun o => word (Γ o)=_),mul_sum]
  apply sum_le_sum
  intro z _
  let pre := some (fun i : Fin k => x i.castSucc)
  by_cases agrees : word z=pre
  · have eq : (fun o => Γ o=z ∧ word (Γ o)=pre) = (fun o => Γ o=z) := by
      funext o
      exact propext ⟨And.left,fun h => ⟨h,h ▸ agrees⟩⟩
    change _≤b*prob P (fun o => Γ o=z ∧ word (Γ o)=pre)
    rw [eq]
    have sub := prob_mono P (fun o => Γ o=z ∧ next o=some x) (fun o => bit o=x (Fin.last k) ∧ Γ o=z)
      (fun o h => ⟨(extendsWord o x h.2).2,h.1⟩)
    rcases (prob_nonneg P (fun o => Γ o=z)).eq_or_lt with dead|live
    · rw [←dead,mul_zero]
      apply sub.trans
      exact (prob_mono P _ (fun o => Γ o=z) (fun _ h => h.2)).trans_eq dead.symm
    · have bound := unbiased z (by simp [agrees,pre]) live (x (Fin.last k))
      rw [prob_condition,div_le_iff₀ live] at bound
      exact sub.trans bound
  · have no (o : Ω) : ¬(Γ o=z ∧ next o=some x) := fun h => agrees (h.1 ▸ (extendsWord o x h.2).1)
    have zero : prob P (fun o => Γ o=z ∧ next o=some x)=0 := by simp [prob,no]
    rw [zero]
    exact mul_nonneg nonneg (prob_nonneg _ _)

/-- Any completing parity word with a large deviation is included in one
of the finite fibers used in the stopped Chernoff estimate. -/
theorem prob_bad_prefix (P : Law Ω) {k : ℕ} (word : Ω → Option (Fin k → Bit)) (t : ℝ) :
    prob P (fun o => ∃ x,word o=some x ∧ t≤|deviation x|) ≤
      ∑ x,if t≤|deviation x| then prob P (fun o => word o=some x) else 0 := by
  apply (prob_union_le P (fun x o => word o=some x ∧ t≤|deviation x|)).trans
  apply sum_le_sum
  intro x _
  by_cases far : t≤|deviation x|
  · simp [far]
  · simp [far,prob]

end
end EvenDegeneracy.Concentration
