import Mathlib.Algebra.Ring.Int.Defs

namespace Nikodym

/-- None of the products of t with a subset of earlier radicands is a rational square. -/
def AvoidRationalSquare (p : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, t => ∀ a b : ℤ, b ≠ 0 → a^2 ≠ (t:ℤ)*b^2
  | n+1, t => AvoidRationalSquare p n t ∧ AvoidRationalSquare p n (p n*t)

/-- At each adjunction the new square class is independent of the preceding ones. -/
def IndependentRadicands (p : ℕ → ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => IndependentRadicands p n ∧ AvoidRationalSquare p n (p n)

end Nikodym
