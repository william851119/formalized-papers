import Oddtown.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Oddtown
open Finset Matrix
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ}

/-- Squared lengths of centered representatives of the row dot products. -/
def energy (L : Matrix I J (ZMod p)) (ξ : J → ZMod p) : ℕ :=
  ∑ i, (L i ⬝ᵥ ξ).valMinAbs.natAbs^2

def Admissible (L : Matrix I J (ZMod p)) (σ : ℝ) : Prop :=
  ∀ ξ : J → ZMod p, ξ≠0 → σ < (energy L ξ : ℝ)

/-- The image of the binary vector with support U under the transpose. -/
def rowSum (L : Matrix I J (ZMod p)) (U : Finset I) : J → ZMod p :=
  ∑ i∈U, L i

/-- The binary probability law of Proposition 3.6 as counting measure
divided by the number of possible supports. -/
def binaryMass (L : Matrix I J (ZMod p)) (x : J → ZMod p) : ℝ := by
  classical
  exact ((univ.filter (fun U : Finset I => rowSum L U=x)).card:ℝ) / 2^Fintype.card I

end
end Oddtown
