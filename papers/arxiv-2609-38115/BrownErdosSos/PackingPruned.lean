import BrownErdosSos.NibbleDegrees
import BrownErdosSos.PackingDegrees
import Mathlib.Order.Filter.AtTopBot.Basic

namespace BrownErdosSos.Packing
open Finset Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t : ℕ}

abbrev Candidate (V : Type*) (n : ℕ) := V ↪ Fin n
abbrev FactorIndex (V : Type*) (n : ℕ) := Finset (Fin n) ⊕ Finset (Candidate V n)

/-- A sparsified system of candidates together with its actual counts and the link
back to the original conflict-free matching problem. -/
structure Pruned (S : Seed V r t) (k n D T C : ℕ) (δ : ℝ) where
  H : Nibble.Factors (Candidate V n) (FactorIndex V n)
  bounds : Nibble.DegreeBounds H S.J.card k C D
  separated : H.separated T
  plentiful : (1-δ)*(n.choose t:ℝ)*D ≤ (H.edges.card:ℝ)*S.J.card
  transfer : ∀A,H.legal A → Matches S A ∧ ∀Q⊆A,¬minimalConflict S k Q

def PrunedSupply (S : Seed V r t) (k : ℕ) (δ : ℝ) :=
  ∃ C : ℕ,∀T D₀ : ℕ,∃D : ℕ,D₀≤D ∧ ∀ᶠ n : ℕ in atTop,Nonempty (Pruned S k n D T C δ)

end
end BrownErdosSos.Packing
