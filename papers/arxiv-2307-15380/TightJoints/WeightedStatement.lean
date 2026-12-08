import TightJoints.VarietyMultiplicity

namespace TightJoints.Varieties
open Multiplicity SetTheory Curves Finset
open scoped Classical
noncomputable section
variable {r : ℕ}

/-- Corollary 6.7. The weight of a color class is its degree-weighted sum. -/
def WeightedBound (k m : Fin r→ℕ) : Prop :=
  ∀ (K P L : Type) [Field K] [Fintype P] [Fintype L]
    (point : P→Point (dimension k m) K), Function.Injective point →
    ∀ (W : L→Variety K (dimension k m)) (color : L→Fin r), (∀ l,(W l).dim=k (color l)) →
    ∀ (marks : P→Finset L), (∀ p,marks p∈edgesAt W color m (point p)) →
    ∀ (w : L→ℝ), (∀ l,0≤w l) →
      (∑ p, (∏ l∈marks p,w l)^(((order m:ℝ)-1)⁻¹)) ≤
      sharpConstant (dimension k m) (order m) k m *
        (∏ i,(∑ l∈univ.filter (fun l => color l=i),w l*(W l).degree)^(m i))^(((order m:ℝ)-1)⁻¹)

end
end TightJoints.Varieties
