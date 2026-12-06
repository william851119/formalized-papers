import Spread.WeakNikodym
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Spread

/-- Conjecture 1.1 as stated on p. 2 of arXiv:2601.20851v2. -/
def conjecture_one_one : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type) [Field F] [Fintype F] (N : Finset (Fin d → F)), IsWeakNikodym N →
      (Fintype.card F : ℝ)^d - C * (Fintype.card F : ℝ)^((d : ℝ) - 1/(d : ℝ)) ≤ (N.card : ℝ)

end Spread
