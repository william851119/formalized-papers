import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace ConvexHoles
open Set
open scoped Classical RealInnerProductSpace
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary topological interior in the ambient space E. -/
def convInterior (s : Set E) : Set E := interior (convexHull ℝ s)

def translate (s : Set E) (v : E) : Set E := (fun x => x+v) '' s

def above (e : E) (s : Set E) : Set E := {x | ∃ y∈s, ∃ a : ℝ, 0≤a ∧ x=y+a • e}

/-- Every selected point is a vertex of the polytope it spans. -/
def ConvexPosition (A : Finset E) : Prop := ∀ a ∈ A, a ∈ (convexHull ℝ (A : Set E)).extremePoints ℝ

def IsHole (V A : Finset E) : Prop :=
  A⊆V ∧ ConvexPosition A ∧ Disjoint (V : Set E) (convInterior (A : Set E))

/-- Definition 10, also for sets before the perturbation to general position. -/
def HoleFree (V : Finset E) (l : ℕ) : Prop :=
  ∀ A⊆V, A.card=l → ∃ x∈V, x∈convInterior (A : Set E)

def GeneralPosition {d : ℕ} (V : Finset (Space d)) : Prop :=
  ∀ s : AffineSubspace ℝ (Space d), Module.finrank ℝ s.direction<d →
    (V.filter (·∈s)).card≤Module.finrank ℝ s.direction+1

def GuaranteedHole (d l : ℕ) : Prop :=
  ∃ N : ℕ, ∀ V : Finset (Space d), N≤V.card → GeneralPosition V →
    ∃ A : Finset (Space d), A.card=l ∧ IsHole V A

noncomputable def guaranteedSize (d : ℕ) : ℕ := sSup {l | GuaranteedHole d l}

section Projection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

abbrev Horizontal (e : H) := (ℝ ∙ e)ᗮ

def project (e : H) : H →L[ℝ] Horizontal e := (ℝ ∙ e)ᗮ.orthogonalProjection

end Projection
end
end ConvexHoles
