import ConvexHoles.Basic

namespace ConvexHoles
open scoped Classical
noncomputable section

/-- Central projection from the origin onto the affine slice of height one. -/
def perspective {d : ℕ} (z : Space d × ℝ) : Space d := z.2⁻¹ • z.1

/-- The configuration strictly above the hyperplane through the pivot. -/
def positiveSide {d : ℕ} (φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ)) (V : Finset (Space (d+1))) :
    Finset (Space (d+1)) := V.filter fun x => 0<(φ x).2

end
end ConvexHoles
