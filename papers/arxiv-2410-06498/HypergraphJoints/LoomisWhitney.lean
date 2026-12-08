import HypergraphJoints.Projections

namespace HypergraphJoints
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d : ℕ} {E : Type*} [Fintype E] {V : Fin d → Type*} [∀ i, Fintype (V i)]

private theorem entropy_uniform_univ {α : Type*} [Fintype α] [Nonempty α] :
    nats (uniform (univ : Finset α) univ_nonempty) = log (Fintype.card α) := by
  let μ := uniform (univ : Finset α) univ_nonempty
  have mass (a : α) : μ.mass a = (Fintype.card α : ℝ)⁻¹ := by simp [μ]
  have hp : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  change nats μ = _
  simp only [nats, mass, term, log_inv, mul_neg, neg_neg, sum_const, card_univ, nsmul_eq_mul]
  rw [←mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- Taking the uniform law on T turns a weighted entropy cover into the logarithmic
cardinality estimate. The allowed coordinate images may be enlarged. -/
theorem projection_log_bound (T : Finset ((i : Fin d) → V i)) (live : T.Nonempty)
    (S : E → Finset (Fin d)) (w : E → ℝ) (nn : ∀ e, 0 ≤ w e)
    (cover : ∀ j, 1 ≤ ∑ e, if j ∈ S e then w e else 0)
    (A : (e : E) → Finset ((i : S e) → V i))
    (restricted : ∀ x∈T, ∀ e, (fun i : S e => x i) ∈ A e) :
    log T.card ≤ ∑ e, w e * log (A e).card := by
  haveI : Nonempty T := ⟨⟨live.choose,live.choose_spec⟩⟩
  let μ := uniform (univ : Finset T) univ_nonempty
  let X : T → (i : Fin d) → V i := Subtype.val
  have bound := weighted_projection_entropy μ X S w nn cover
  rw [nats_push_inj μ X Subtype.val_injective, entropy_uniform_univ, Fintype.card_coe] at bound
  apply bound.trans
  apply sum_le_sum
  intro e _
  let law := push μ (fun a (i : S e) => X a i)
  have sub : support law ⊆ A e := by
    intro y hy
    obtain ⟨x,rfl,_⟩ := (push_mass_pos_iff μ (fun a (i : S e) => X a i) y).mp ((mem_support law y).mp hy)
    exact restricted x.val x.property e
  apply mul_le_mul_of_nonneg_left _ (nn e)
  exact (support_bound law).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty law)))
    (Nat.cast_le.mpr (card_le_card sub)))

/-- Theorem 2.5, allowing zero weights and finite alphabets that vary by coordinate. -/
theorem theorem2_5 (T : Finset ((i : Fin d) → V i)) (S : E → Finset (Fin d)) (w : E → ℝ)
    (nn : ∀ e, 0 ≤ w e) (cover : ∀ j, 1 ≤ ∑ e, if j ∈ S e then w e else 0) :
    (T.card : ℝ) ≤ ∏ e, ((T.image (fun x (i : S e) => x i)).card : ℝ) ^ w e := by
  rcases T.eq_empty_or_nonempty with z|live
  · rw [z,card_empty,Nat.cast_zero]; exact prod_nonneg fun e _ => rpow_nonneg (Nat.cast_nonneg _) _
  let A (e : E) := T.image (fun x (i : S e) => x i)
  have ap (e : E) : (0 : ℝ) < (A e).card := Nat.cast_pos.mpr (card_pos.mpr (live.image _))
  have bound := projection_log_bound T live S w nn cover A (fun x hx e => mem_image_of_mem _ hx)
  have rhs : (∑ e, w e * log (A e).card) = log (∏ e, ((A e).card : ℝ) ^ w e) := by
    rw [log_prod (fun e _ => (rpow_pos_of_pos (ap e) _).ne')]
    simp_rw [log_rpow (ap _)]
  rw [rhs] at bound
  exact (log_le_log_iff (Nat.cast_pos.mpr (card_pos.mpr live)) (prod_pos fun e _ => rpow_pos_of_pos (ap e) _)).mp bound

end
end HypergraphJoints
