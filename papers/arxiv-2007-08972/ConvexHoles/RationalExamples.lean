import ConvexHoles.PolynomialSequences
import ConvexHoles.TowerBounds
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

namespace ConvexHoles
open AlmostNets Polynomial Finset
open scoped Classical
noncomputable section

private def placeDegree : Fin 3 → ℕ := ![1,1,2]
private def place : Fin 3 → Poly 2 := ![X,X+1,X^2+X+1]

private theorem degree_place (i : Fin 3) : (place i).natDegree=placeDegree i := by
  fin_cases i
  · change (X : Poly 2).natDegree=1
    exact natDegree_X
  · change (X+1 : Poly 2).natDegree=1
    compute_degree <;> decide
  · change (X^2+X+1 : Poly 2).natDegree=2
    compute_degree <;> decide

private theorem place_coprime : Pairwise fun i j => IsCoprime (place i) (place j) := by
  have ab : IsCoprime (X:Poly 2) (X+1) := ⟨-1,1,by ring⟩
  have ac : IsCoprime (X:Poly 2) (X^2+X+1) := ⟨-(X+1),1,by ring⟩
  have bc : IsCoprime (X+1:Poly 2) (X^2+X+1) := ⟨-X,1,by ring⟩
  intro i j ne
  have ba := ab.symm
  have ca := ac.symm
  have cb := bc.symm
  fin_cases i <;> fin_cases j <;> simp_all [place]

private def rationalPlace (i : Fin 3) : Radix 2 (placeDegree i) where
  polynomial := place i
  nonzero := by
    intro eq
    have h := degree_place i
    rw [eq,natDegree_zero] at h
    have pos : 0 < placeDegree i := by fin_cases i <;> decide
    omega
  degree_eq := degree_place i
  positive := by fin_cases i <;> decide

/-- The binary rational-function-field sequence with one or two rational
  coordinate places has quality parameter zero. -/
theorem rational_zero_sequence (s : ℕ) (hs : 0<s) (hs' : s≤2) :
    ∃ X : BinaryExpansion s, ExactSequence X 0 := by
  let inc : Fin s ↪ Fin 3 := Fin.castLEEmb (by omega)
  let p := fun i : Fin s => rationalPlace (inc i)
  refine ⟨polynomialExpansion p, polynomial_sequence p (fun i j eq => place_coprime (inc.injective.ne eq)) ?_ ?_⟩
  · exact ⟨⟨0,hs⟩, rfl⟩
  · have one (i : Fin s) : placeDegree (inc i)=1 := by
      have h : i.val=0 ∨ i.val=1 := by omega
      rcases h with h|h
      · have eq : inc i=0 := Fin.ext h
        rw [eq]; rfl
      · have eq : inc i=1 := Fin.ext h
        rw [eq]; rfl
    simp [one]

/-- The two linear places and the irreducible quadratic X²+X+1
give the (1,3)-sequence reported in Table III. -/
theorem rational_three_sequence :
    ∃ X : BinaryExpansion 3, ExactSequence X 1 := by
  refine ⟨polynomialExpansion rationalPlace, polynomial_sequence rationalPlace place_coprime ⟨0,rfl⟩ ?_⟩
  decide

end
end ConvexHoles
