import HypergraphJoints.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

def NoIsolates (H : Finset (Finset (Fin d))) : Prop :=
  ∀j,∃e∈H,j∈e

/-- Fractional edge covers of the uncolored simple pattern. -/
structure Cover (H : Finset (Finset (Fin d))) (w : H→ℝ) : Prop where
  nonneg : ∀e,0≤w e
  cover : ∀j : Fin d,1≤∑e : H,if j∈e.val then w e else 0

/-- Vertex weights in the dual of the fractional edge-cover problem. -/
structure Dual (H : Finset (Finset (Fin d))) (x : Fin d→ℝ) : Prop where
  nonneg : ∀j,0≤x j
  edge : ∀e∈H, (∑j∈e,x j)≤1

def rho (H : Finset (Finset (Fin d))) : ℝ :=
  sInf {z : ℝ | ∃w : H→ℝ,Cover H w ∧ (∑e,w e)=z}

end
end HypergraphJoints.Cone
