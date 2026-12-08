import BrownErdosSos.AlterationAverages
import BrownErdosSos.ConflictDeletion
import Mathlib.Tactic.Linarith

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N r t : ℕ}

def tupleProbability (B : Graph V) (ρ δ : ℝ) {q : ℕ} (F : Fin q→Transversal V N) :=
  Nibble.prob univ (sampleRate B N ρ δ) (fun ω=>∀i,F i∈selected B ω)

theorem conflict_expectation (S : Seed V r t) (a b : ℕ) (ρ δ : ℝ) :
    average (sampleRate (dangerous S b) N ρ δ) (fun ω=>(conflicts S a b (selected _ ω)).card)=
      ∑q : Arity a, ∑c : ConflictCode (dangerous S b) q.val, ∑F : Fin q.val→Transversal V N,
        if Recorded S a b F c then tupleProbability (dangerous S b) ρ δ F else 0 := by
  classical
  rw [average_card _ univ _ (fun _=>subset_univ _)]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro F _
  by_cases rec : Recorded S a b F c
  · rw [if_pos rec]
    unfold tupleProbability
    congr 1
    funext ω
    simp [conflicts,rec]
  · simp [Nibble.prob,conflicts,rec]

def qualify (B : Graph V) (q N u w : ℕ) : Finset (Fin q→Transversal V N) :=
  univ.filter fun F=>Function.Injective F ∧ u≤vertexOverlap F ∧ dangerousOverlap B F≤w

theorem two_class_bound (S : Seed V r t) (a b q : ℕ) (c : ConflictCode (dangerous S b) q)
    (ρ δ : ℝ) (valid : ∀z : Atom (dangerous S b) N,0≤sampleRate _ N ρ δ z ∧ sampleRate _ N ρ δ z≤1)
    (u₁ w₁ u₂ w₂ : ℕ)
    (covers : ∀F : Fin q→Transversal V N,Recorded S a b F c →
      F∈qualify (dangerous S b) q N u₁ w₁ ∨ F∈qualify (dangerous S b) q N u₂ w₂) :
    (∑F : Fin q→Transversal V N,if Recorded S a b F c then tupleProbability (dangerous S b) ρ δ F else 0)≤
      (∑F∈qualify (dangerous S b) q N u₁ w₁,tupleProbability (dangerous S b) ρ δ F)+
      (∑F∈qualify (dangerous S b) q N u₂ w₂,tupleProbability (dangerous S b) ρ δ F) := by
  classical
  unfold qualify
  rw [sum_filter,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun F _=>?_
  have nonneg : 0≤tupleProbability (dangerous S b) ρ δ F :=
    Nibble.prob_nonneg (fun z _=>valid z) _
  by_cases rec : Recorded S a b F c
  · rcases covers F rec with h|h <;> obtain ⟨_,ok⟩ := mem_filter.mp h
    · rw [if_pos rec,if_pos ok]
      split_ifs <;> linarith
    · rw [if_pos rec,if_pos ok]
      split_ifs <;> linarith
  · rw [if_neg rec]
    split_ifs <;> linarith

end
end BrownErdosSos.Alteration
