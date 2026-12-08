import KKEntropy.Shearer
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace HypergraphJoints
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d : ℕ} {E Ω : Type*} [Fintype E] [Fintype Ω] {V : Fin d → Type*} [∀ i, Fintype (V i)]

omit [Fintype Ω] [∀ i, Fintype (V i)] in
private theorem repeated_count (m : E → ℕ) (S : E → Finset (Fin d)) (j : Fin d) :
    (univ.filter (fun e : (i : E) × Fin (m i) => j ∈ S e.1)).card =
      ∑ i, if j ∈ S i then m i else 0 := by
  rw [card_filter]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases hi : j ∈ S i <;> simp [hi]

/-- Real-weight projection entropy follows from the independently proved integer
cover inequality by replicating each edge a rounded number of times. -/
theorem weighted_projection_entropy (μ : Law Ω) (X : Ω → (i : Fin d) → V i)
    (S : E → Finset (Fin d)) (w : E → ℝ) (nn : ∀ e, 0 ≤ w e)
    (cover : ∀ j, 1 ≤ ∑ e, if j ∈ S e then w e else 0) :
    nats (push μ X) ≤ ∑ e, w e * KKEntropy.restrictedH μ X (S e) := by
  let h (e : E) := KKEntropy.restrictedH μ X (S e)
  have entropy_nn (e : E) : 0 ≤ h e := nats_nonneg _
  have estimate (k : ℕ) : (k : ℝ) * nats (push μ X) ≤
      (k : ℝ) * ∑ e, w e * h e + ∑ e, h e := by
    let m (e : E) := ⌈(k : ℝ) * w e⌉₊
    have enough (j : Fin d) : k ≤ ∑ e, if j ∈ S e then m e else 0 := by
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      calc
        (k : ℝ) ≤ k * ∑ e, if j ∈ S e then w e else 0 := by
          simpa using mul_le_mul_of_nonneg_left (cover j) (Nat.cast_nonneg (α := ℝ) k)
        _ = ∑ e, if j ∈ S e then (k : ℝ) * w e else 0 := by simp [mul_sum, mul_ite]
        _ ≤ _ := by
          apply sum_le_sum
          intro e _
          split
          · simpa [*] using Nat.le_ceil ((k : ℝ) * w e)
          · simp [*]
    have bound := KKEntropy.theorem2_4 μ X (fun z : (e : E) × Fin (m e) => S z.1) k
      (fun j => (repeated_count m S j) ▸ enough j)
    rw [Fintype.sum_sigma] at bound
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    apply bound.trans
    rw [mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro e _
    calc
      (m e : ℝ) * h e ≤ ((k : ℝ)*w e + 1) * h e := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) (nn e))).le (entropy_nn e)
      _ = _ := by ring
  by_contra! bad
  let gap := nats (push μ X) - ∑ e, w e * h e
  have gp : 0 < gap := sub_pos.mpr bad
  obtain ⟨k,hk⟩ := exists_nat_gt ((∑ e, h e) / gap)
  have strict := (div_lt_iff₀ gp).mp hk
  dsimp [gap] at strict
  linarith [estimate k]

end
end HypergraphJoints
