import BrownErdosSos.TripleTheorem
import BrownErdosSos.UpperLimits

namespace BrownErdosSos
open Filter
open scoped Topology
noncomputable section

/-- Question 5.1 asks for the value L in this relation for each ℓ ≥ 4. -/
def EvenTripleCoefficient (ℓ : ℕ) (L : ℝ) := Tendsto (density 3 2 (2*ℓ)) atTop (𝓝 L)

/-- Section 5 bounds the exceptional coefficients for every ℓ ≥ 2. -/
theorem section5_bounds {ℓ : ℕ} (h : 2≤ℓ) :
    ∃L : ℝ,EvenTripleCoefficient ℓ L ∧ (1:ℝ)/6<L ∧ L≤1/5 := by
  obtain ⟨_,lim,lo⟩ := theorem1_2 (k:=2*ℓ) (by omega) ⟨ℓ,by omega⟩
  refine ⟨_,lim,lo,?_⟩
  have hi := odd_limsup (r:=3) (t:=2) (k:=2*ℓ) (by decide) (by decide) (by omega)
  rw [lim.limsup_eq] at hi
  norm_num [Nat.choose,Nat.factorial] at hi ⊢
  exact hi

end
end BrownErdosSos
