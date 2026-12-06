import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The closed neighborhoods, clique incidences and distinguished vertices
of the two tuple classes in Chao and Dong's proof. -/

namespace GLS
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def closed (v : V) : Finset V := insert v (G.neighborFinset v)

def touching (t : ℕ) (v : V) : Finset (Finset V) :=
  (G.cliqueFinset t).filter fun S ↦ ¬ Disjoint S (closed G v)

/-- All possible first entries of a good Φ-tuple with underlying vertex set H. -/
noncomputable def phiCenters (H : Finset V) : Finset V := by
  classical
  exact H.filter fun u ↦ G.IsClique (H.erase u : Finset V) ∧ ∃ v ∈ H.erase u, G.Adj u v

/-- All possible first entries of a good Ω-tuple with underlying vertex set H. -/
noncomputable def omegaCenters (H : Finset V) : Finset V := by
  classical
  exact H.filter fun w ↦ (∀ v ∈ H.erase w, G.Adj w v) ∧
    ∃ u ∈ H.erase w, G.IsClique ((H.erase w).erase u : Finset V)

end GLS
