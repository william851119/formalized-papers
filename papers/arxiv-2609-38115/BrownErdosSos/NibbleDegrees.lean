import BrownErdosSos.NibbleCavity

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

def Factors.resources (H : Factors X I) (x : X) := (H.incident x).filter (fun i=>H.resource i=true)
def Factors.level (H : Factors X I) (x : X) (j : ℕ) :=
  (H.incident x).filter (fun i=>H.resource i=false ∧ (H.scope i).card=j)

/-- Degree hypotheses after sampling and removing short incidence cycles. -/
structure DegreeBounds (H : Factors X I) (h k C D : ℕ) : Prop where
  supported : ∀i∈H.factors,H.scope i⊆H.edges
  capacity : ∀i∈H.factors,H.resource i=true → (H.scope i).card≤D
  resources : ∀x∈H.edges,(H.resources x).card≤h
  arity : ∀i∈H.factors,H.resource i=false → 2≤(H.scope i).card ∧ (H.scope i).card≤k
  level : ∀x∈H.edges,∀j,2≤j→j≤k→(H.level x j).card≤C*D^(j-1)

end
end BrownErdosSos.Nibble
