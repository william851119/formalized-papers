import ConvexHoles.OmittedRemark
import ConvexHoles.MainBounds

namespace ConvexHoles
open Filter
noncomputable section

/-- The distinct geometric bound printed after Theorem 1. The arithmetic error in the
stated derivation does not determine the truth of this proposition. -/
def printedDimensionFiveBound : Prop := guaranteedSize 5 ≤ 988

/-- The Section 3 exponential-hole conjecture with a uniform exponential base. -/
def exponentialGuaranteedHoles : Prop :=
  ∃ c : ℝ, 1<c ∧ ∀ᶠ d : ℕ in atTop, c^d ≤ (guaranteedSize d : ℝ)

/-- A reading of the omitted chart argument that retains its preceding general-position
hypothesis. The collinear counterexample concerns the unrestricted version. -/
def generalPositionChartHole (d : ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, ∀ Y : Finset (BinaryPoint (d+1) m), N≤Y.card →
    GeneralPosition (Y.image (hortonPoint d m)) →
      ∃ A : Finset (Space (d+1)), A.card=2^(d+1) ∧ IsHole (Y.image (hortonPoint d m)) A

end
end ConvexHoles
