import ColorfulKK.CouplingBoundary

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture

/-- The two-error bound printed in Proposition 6.16 for finite conditionally
independent triples. Each fork samples its outer coordinates independently given the center. -/
def printedProposition6_16 : Prop :=
  ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (P Q : Law β)
    (A A' : β → Law α) (C C' : β → Law γ) (ε₁ ε₂ : ℝ), 0<ε₁ → 0<ε₂ →
    tv (joint P A) (joint Q A') ≤ ε₁ → tv (joint P C) (joint Q C') ≤ ε₂ →
    tv (fork P A C) (fork Q A' C') ≤ ε₁+ε₂

theorem printedProposition6_16_false : ¬ printedProposition6_16 :=
  fun h => proposition6_16_printed_false (h Bool Bool Bool)

end ColorfulKK
