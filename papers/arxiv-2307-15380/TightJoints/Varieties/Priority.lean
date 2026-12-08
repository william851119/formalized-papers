import TightJoints.Varieties.Layers

namespace TightJoints.Varieties.Sites
open Module Finset
open KKEntropy.Questions.FlatCounts.Jets (advance before before_succ before_self)
open scoped Classical
noncomputable section
variable {d : ℕ} {K P : Type*} [Field K] [DecidableEq P] [Fintype P] {V : Variety K d} (X : Sites V P)
/-- The finite sum of nonredundant rank increments assigned to a point
on the variety by the additive degree handicaps. -/
def assigned (ℓ : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) :=
  ∑ r∈range (X.cutoff n+1),X.increment n (before ℓ a p r) p

theorem assigned_bounded (ℓ : P→ℕ) (a : P→ℤ) (n : ℕ) {p q : P}
    (far : a p<a q-(X.cutoff n:ℕ)) : X.assigned ℓ a n p=0 := by
  apply sum_eq_zero
  intro r hr
  have big : X.cutoff n<before ℓ a p r q := by unfold before; split <;> omega
  unfold increment
  rw [X.exhausted n _ big]
  simp

theorem assigned_mono (ℓ : P→ℕ) (a b : P→ℤ) (n : ℕ) {p : P}
    (relative : ∀ q,a p-a q≤b p-b q) : X.assigned ℓ a n p≤X.assigned ℓ b n p := by
  apply sum_le_sum
  intro r _
  apply X.increment_antitone n _ (by simp [before_self])
  intro q
  have := relative q
  apply Int.toNat_le_toNat
  omega

/-- One unit of handicap at another point changes the total number of
selected conditions by at most one polynomial-degree layer. -/
theorem assigned_unit (ℓ : P→ℕ)
    (a : P→ℤ) (n : ℕ) {p q : P} (diff : p≠q) :
    let b := Function.update a q (a q+1)
    X.assigned ℓ b (n+1) p≤X.assigned ℓ a (n+1) p ∧
    X.assigned ℓ a (n+1) p≤X.assigned ℓ b (n+1) p+(V.dimension (n+1)-V.dimension n) := by
  let b := Function.update a q (a q+1)
  have bp : b p=a p := Function.update_of_ne diff ..
  constructor
  · apply X.assigned_mono
    intro j; by_cases eq : j=q <;> simp [diff,eq]; omega
  · let v := before ℓ a p
    have cap := X.order_layer_sum diff v n (X.cutoff (n+1)+1) (before_succ ℓ a p)
    have step (r : ℕ) : X.increment (n+1) (advance (v r) q) p ≤ X.increment (n+1) (before ℓ b p r) p := by
      apply X.increment_antitone (n+1) _ (by simp [advance,diff,v,before_self])
      intro j
      by_cases eq : j=q
      · subst j
        simp only [advance,Function.update_self,before,bp,Function.update_self,b,v]
        split <;> omega
      · simp [advance,eq,v,before,b,diff]
    exact cap.trans (Nat.add_le_add_right (sum_le_sum (fun r _ => step r)) _)

end
end TightJoints.Varieties.Sites
