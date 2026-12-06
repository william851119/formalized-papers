import Rainbow.Factors
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting the factored injection of Lemma 2.1 on an arbitrary finite graph. -/

namespace Rainbow.Counting

open scoped Classical BigOperators

variable {V : Type u} [Fintype V]

/-- The number of ordered rainbow triangles rooted at `x`. -/
noncomputable def rootedCount (g : Graph V) (x : V) : ℕ := Nat.card (Rooted g x)

/-- The number of neighbors of `x` joined to it by a fixed color. -/
noncomputable def degree (g : Graph V) (x : V) (c : Color) : ℕ := Nat.card (Neighbors g x c)

/-- Unrestricted finite-cardinality form of the local injection. Every red edge
is counted as a set of endpoints. No orientation is counted twice. -/
theorem local_count_bound (g : Graph V) (x : V) :
    rootedCount g x * (∑ y : Neighbors g x .blue, (rootedCount g x + rootedCount g y.val)) ≤
      degree g x .green * (degree g x .blue * (degree g x .blue * Nat.card (Edges g .red))) := by
  obtain ⟨f, hf⟩ := factor_injection g x
  have h := Nat.card_le_card_of_injective f (fun {a b} h => hf a b h)
  simpa only [SourceFactors, TargetFactors, Nat.card_prod, Nat.card_sigma, Nat.card_sum,
    rootedCount, degree] using h

end Rainbow.Counting
