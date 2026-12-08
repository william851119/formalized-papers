import TightJoints.WeightedLimit
import TightJoints.Varieties.ImportanceExponent

namespace TightJoints.Varieties
open SetTheory Curves Finset
open scoped Classical
variable {r : ℕ} {k m : Fin r→ℕ} {K P L : Type} [Field K] [Fintype P] [Fintype L] [Nonempty P]

/-- Corrected Corollary 6.8 for arbitrary degrees. -/
theorem corollary6_8 (large : 1<order m) (mp : ∀i,0<m i)
    (point : P→Point (dimension k m) K) (inj : Function.Injective point)
    (W : L→Variety K (dimension k m)) (color : L→Fin r) (dim : ∀l,(W l).dim=k (color l))
    (marks : P→Finset L) (joint : ∀p,marks p∈edgesAt W color m (point p)) :
    (∑p,(∏l∈marks p,((markedCount marks l:ℝ)/(W l).degree))^(((order m:ℝ)-1)⁻¹))/(Fintype.card P:ℝ) ≤
      ((((dimension k m).factorial:ℝ)*Fintype.card P)/(∏i,((k i).factorial:ℝ)^(m i)))^(((order m:ℝ)-1)⁻¹) :=
  corollary6_8_of_weighted (corollary6_7 large mp) large mp point inj W color dim marks joint

/-- Corollary 6.8 as printed for families of degree one. -/
theorem corollary6_8_degree_one (large : 1<order m) (mp : ∀i,0<m i)
    (point : P→Point (dimension k m) K) (inj : Function.Injective point)
    (W : L→Variety K (dimension k m)) (color : L→Fin r) (dim : ∀l,(W l).dim=k (color l))
    (degree : ∀l,(W l).degree=1) (marks : P→Finset L) (joint : ∀p,marks p∈edgesAt W color m (point p)) :
    (∑p,(∏l∈marks p,(markedCount marks l:ℝ))^(((order m:ℝ)-1)⁻¹))/(Fintype.card P:ℝ) ≤
      ((((dimension k m).factorial:ℝ)*Fintype.card P)/(∏i,((k i).factorial:ℝ)^(m i)))^(((order m:ℝ)-1)⁻¹) :=
  corollary6_8_degree_one_of_weighted (corollary6_7 large mp) large mp point inj W color dim degree marks joint

end TightJoints.Varieties
