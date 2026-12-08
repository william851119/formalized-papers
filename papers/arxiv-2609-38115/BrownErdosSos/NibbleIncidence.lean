import BrownErdosSos.NibbleCavity
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace BrownErdosSos.Nibble
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

/-- The bipartite incidence graph of the live candidates and active factors. -/
def Factors.incidence (H : Factors X I) : SimpleGraph (X ⊕ I) where
  Adj
    | .inl x, .inr i | .inr i, .inl x => x∈H.edges ∧ i∈H.factors ∧ x∈H.scope i
    | _, _ => False
  symm := ⟨by rintro (x|i) (y|j) h <;> exact h⟩
  loopless := ⟨by rintro (x|i) <;> simp⟩

def Factors.NoShortCycle (H : Factors X I) (L : ℕ) :=
  ∀ v (p : H.incidence.Walk v v), p.IsCycle → L < p.length

end
end BrownErdosSos.Nibble
