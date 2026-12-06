import Kakeya.Lines
import Kakeya.Dehomogenize
import Kakeya.IndexCounts

/-! Definition 8 and the test monomial support in §3. -/

namespace Kakeya
variable {F : Type*} [Field F] {n : ℕ}

def VanishesAlong (q r R : ℕ) (a : Fin (n+1) → F) (b : Fin n → F) (t : F)
    (f : Poly (Fin (n+1)) F) : Prop :=
  ∀ i : Exponent n, i.degree < r → (Polynomial.X-Polynomial.C t)^(R-i.degree/q) ∣
    lineRestriction a (Fin.cons 1 b) (hasse (i.cons 0) f)

def testSupport (n q r : ℕ) : Set (Exponent (n+1)) :=
  {m | splitExponent m ∈ testIndices n q r}

end Kakeya
