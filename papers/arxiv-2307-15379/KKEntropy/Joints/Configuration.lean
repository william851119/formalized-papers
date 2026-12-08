import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace KKEntropy.Joints

/-- A finite configuration is indexed by P for the marked joints and L for
the lines. Each point has d chosen incident lines with independent directions.
The parametrization keeps the coordinates of the points explicit. -/
structure Configuration (F P L : Type*) [Field F] (d : ℕ) where
  point : P → Fin d → F
  distinct : Function.Injective point
  base : L → Fin d → F
  direction : L → Fin d → F
  pick : P → Fin d → L
  incident : ∀ p i, ∃ t : F, point p = base (pick p i) + t • direction (pick p i)
  independent : ∀ p, LinearIndependent F (fun i => direction (pick p i))

namespace Configuration
variable {F P L : Type*} [Field F] {d : ℕ}

theorem pick_injective (C : Configuration F P L d) (p : P) : Function.Injective (C.pick p) :=
  fun _ _ h => (C.independent p).injective (congrArg C.direction h)

end Configuration
end KKEntropy.Joints
