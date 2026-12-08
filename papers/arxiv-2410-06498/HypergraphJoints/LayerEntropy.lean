import HypergraphJoints.UniformLayers
import HypergraphJoints.SharpArrangement

namespace HypergraphJoints.Sharp
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

def mappedSubset {k : ℕ} (s : E → Finset X) (size : ∀ e, (s e).card = k)
    (z : (X ≃ Y) × E) : Layer Y k :=
  ⟨(s z.2).map z.1.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by simp [size]⟩⟩

theorem nats_equiprobable {A : Type*} [Fintype A] (μ : Law A)
    (eq : ∀ a b, μ.mass a = μ.mass b) : nats μ = log (Fintype.card A) := by
  obtain ⟨a,ha⟩ := support_nonempty μ
  have pos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  have all (b : A) := eq b a
  have norm := μ.total
  simp only [all, sum_const,card_univ,nsmul_eq_mul] at norm
  have fixed (b : A) : μ.mass b = (Fintype.card A : ℝ)⁻¹ := by
    rw [all]; exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using norm)
  simp only [nats,term,fixed,log_inv,mul_neg,neg_neg,sum_const,card_univ,nsmul_eq_mul]
  rw [←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]

/-- The selected subset has a uniform image even if its own distribution is
arbitrary, provided all possible choices have the same cardinality. -/
theorem random_layer_entropy [DecidableEq X] [DecidableEq Y] [Nonempty (X ≃ Y)] (q : Law E) {k : ℕ}
    (s : E → Finset X) (size : ∀ e, (s e).card = k) :
    nats (push (independent randomBijection q) (mappedSubset (Y := Y) s size)) =
      log ((Fintype.card Y).choose k : ℝ) := by
  rw [←layer_card (V := Y) k]
  apply nats_equiprobable
  intro t u
  let μ : Law (X ≃ Y) := randomBijection
  have value (t : Layer Y k) : (push (independent μ q) (mappedSubset s size)).mass t =
      ∑ e, (push μ (fun a : X ≃ Y => (s e).map a.toEmbedding)).mass t.val * q.mass e := by
    rw [push_mass,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro e _
    rw [push_mass,sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases eq : (s e).map a.toEmbedding = t.val
    · have ht : mappedSubset s size (a,e) = t := Subtype.ext eq
      simp [ht,eq,independent]
    · have ht : mappedSubset s size (a,e) ≠ t := fun h => eq (congrArg Subtype.val h)
      simp [ht,eq]
  rw [value t,value u]
  apply sum_congr rfl
  intro e _
  rw [map_equiprobable (s e) t.val u.val ((layer_size t).trans (layer_size u).symm)]

end
end HypergraphJoints.Sharp
