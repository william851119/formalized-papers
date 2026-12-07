import RedBlue.Basic

namespace RedBlue
open Finset ConvexHoles
open scoped Classical
noncomputable section

/-- A monochromatic empty triangle may have either color. -/
def monochromatic (R B : Finset Point) : Finset (Finset Point) :=
  ((R ∪ B).powersetCard 3).filter (fun A => (A ⊆ R ∨ A ⊆ B) ∧ CleanIn (R ∪ B) A)

/-- Questions 1 and 2 minimize a specified triangle count over balanced
disjoint color classes whose union is in general position. -/
def balancedMinimum (count : Finset Point → Finset Point → ℕ) (n : ℕ) : ℕ :=
  sInf {k | ∃ R B : Finset Point, R.card=n ∧ B.card=n ∧ Disjoint R B ∧
    GeneralPosition (R∪B) ∧ count R B=k}

def leastMonochromatic := balancedMinimum fun R B => (monochromatic R B).card

def leastRedRedBlue := balancedMinimum fun R B => (triangles R B Set.univ).card

/-- Conjecture 1, with the standing assumption that there are at least as
many blue points as red. -/
def quadraticConjecture : Prop := ∃ k : ℝ, 0<k ∧ ∃ N : ℕ, ∀ R B : Finset Point,
  Disjoint R B → GeneralPosition (R∪B) → N≤R.card → R.card≤B.card →
    k*(R.card : ℝ)^2 ≤ (triangles R B Set.univ).card

end
end RedBlue
