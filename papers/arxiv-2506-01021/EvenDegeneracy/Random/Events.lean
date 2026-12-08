import EvenDegeneracy.Random.Coordinates
import EvenDegeneracy.Random.ParityObservation

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω X : Type*} [Fintype Ω] [Fintype X]

theorem prob_after_push (P : Law Ω) (f : Ω→X) (E : X→Prop) :
    prob (push P f) E=prob P (fun o=>E (f o)) := by
  simp only [prob_indicator]
  exact push_expect P f _

theorem event_bounds {ε : ℝ} (P Q : Law X) (close : Close ε P Q) (E : X→Prop) :
    (1-ε)*prob Q E ≤ prob P E ∧ prob P E ≤ (1-ε)⁻¹*prob Q E := by
  have bounds (x : X) : (1-ε)*Q.mass x ≤ P.mass x ∧ P.mass x ≤ (1-ε)⁻¹*Q.mass x := by
    by_cases live : x∈support P
    · have pos : 0<Q.mass x := (mem_support Q x).mp (close.1 ▸ live)
      have h := close.2 x live
      exact ⟨(le_div_iff₀ pos).mp h.1,(div_le_iff₀ pos).mp h.2⟩
    · have zero : P.mass x=0 := le_antisymm (le_of_not_gt (fun p=>live ((mem_support P x).mpr p))) (P.nonneg x)
      have off : x∉support Q := close.1 ▸ live
      have zero' : Q.mass x=0 := le_antisymm (le_of_not_gt (fun p=>off ((mem_support Q x).mpr p))) (Q.nonneg x)
      simp [zero,zero']
  simp only [prob,mul_sum]
  constructor
  · exact sum_le_sum (fun x _=>by by_cases h:E x <;> simp only [h,if_true,if_false,mul_zero] <;> first | exact (bounds x).1 | rfl)
  · exact sum_le_sum (fun x _=>by by_cases h:E x <;> simp only [h,if_true,if_false,mul_zero] <;> first | exact (bounds x).2 | rfl)

theorem prob_union_le {J : Type*} [Fintype J] (P : Law Ω) (E : J→Ω→Prop) :
    prob P (fun x=>∃j,E j x) ≤ ∑j,prob P (E j) := by
  simp only [prob]
  rw [sum_comm (s:=(univ : Finset J))]
  apply sum_le_sum
  intro x _
  by_cases h : ∃j,E j x
  · rw [if_pos h]
    obtain ⟨j,hj⟩ := h
    exact (show P.mass x = if E j x then P.mass x else 0 by simp [hj]).trans_le
      (single_le_sum (f:=fun j=>if E j x then P.mass x else 0)
        (fun j _=>by split <;> first | exact P.nonneg _ | rfl) (mem_univ j))
  · rw [if_neg h]
    exact sum_nonneg (fun _ _=>by split <;> first | exact P.nonneg _ | rfl)

theorem prob_mono (P : Law Ω) (S T : Ω→Prop) (sub : ∀x,S x→T x) : prob P S ≤ prob P T := by
  apply sum_le_sum
  intro x _
  by_cases hs : S x
  · simp [hs,sub x hs]
  · by_cases ht : T x <;> simp [hs,ht,P.nonneg]

theorem prob_add_compl (P : Law Ω) (E T : Ω→Prop) :
    prob P (fun x=>T x ∧ E x)+prob P (fun x=>T x ∧ ¬E x)=prob P T := by
  simp only [prob,←sum_add_distrib]
  exact sum_congr rfl (fun x _=>by by_cases h:E x <;> simp [h])

end
end EvenDegeneracy.Random
