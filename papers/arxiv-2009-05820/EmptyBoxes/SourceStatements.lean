import EmptyBoxes.RoundingBoundary
import EmptyBoxes.Asymptotic
import EmptyBoxes.TorusGap
import EmptyBoxes.TorusBound

namespace EmptyBoxes
open Real

/-- Claim 8 for the prime list actually specified in the first stage. -/
def PrintedShiftSeparation : Prop :=
  ∀ (d : ℕ), 3≤d → ∀ i : Fin d, let p := originalBase d i
    ∀ a b : ℝ, 1/(p:ℝ)≤a → a<b → b≤1 → ∀ r t : ℕ, r≤d → t≤d →
      BadInterval p (a-gridShift p r) (b-gridShift p r) →
      BadInterval p (a-gridShift p t) (b-gridShift p t) → r=t

theorem not_printedShiftSeparation : ¬PrintedShiftSeparation := by
  intro h
  have rule := h 3 (by decide) (0 : Fin 3)
  have seven : originalBase 3 0=7 := Nat.nth_prime_three_eq_seven
  dsimp only at rule
  rw [seven] at rule
  have eq := rule (1/7) (1/7+1/49) (by norm_num) (by norm_num) (by norm_num) 0 3
    (by decide) (by decide) claim8_seven_counterexample.1 claim8_seven_counterexample.2
  omega

/-- Proposition 8 with all positive dimensions admitted by its
printed statement. -/
def PrintedTorusBound : Prop :=
  ∀ d n : ℕ, 0<d → 0<n → d∣n → minTorusDispersion d n≤
    32000*(exp 1/2)^d*(d:ℝ)^3*log d/n

theorem not_printedTorusBound : ¬PrintedTorusBound := by
  intro h
  apply proposition8_false_in_dimension_one (n:=2) (by decide)
  simpa only [Nat.cast_one] using h 1 2 (by decide) (by decide) (one_dvd 2)

/-- The final conjecture on the order of the fixed-dimensional
asymptotic constants as dimension tends to infinity. -/
def DispersionConjecture : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ D : ℕ, ∀ d≥D,
    c*d*log d≤asymptoticDispersion d ∧ asymptoticDispersion d≤C*d*log d

end EmptyBoxes
