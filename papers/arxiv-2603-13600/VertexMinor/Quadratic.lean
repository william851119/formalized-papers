import EvenDegeneracy.Random.Bits
import Mathlib.LinearAlgebra.Matrix.Rank

namespace VertexMinor
open Matrix EvenDegeneracy.Random Finset
open scoped Matrix
variable {ι : Type*} [Fintype ι]

/-- The polar matrix of a Boolean quadratic polynomial. Its off-diagonal entries
are the coefficients of distinct-variable monomials. -/
def HasPolar (f : (ι → ZMod 2) → ZMod 2) (A : Matrix ι ι (ZMod 2)) : Prop :=
  ∀ x y, f (x+y) + f x + f y + f 0 = x ⬝ᵥ (A *ᵥ y)

/-- The expectation of the quadratic sign under independent Bernoulli bits. -/
noncomputable def bias [DecidableEq ι] (p : ℝ) (hp : 0≤p) (hq : p≤1)
    (f : (ι→ZMod 2)→ZMod 2) : ℝ :=
  ∑ x,(iidBits p hp hq ι).mass x * character (f x)

end VertexMinor
