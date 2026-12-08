import HypergraphJoints.KeyRankLimit
import HypergraphJoints.KeyComponents
import HypergraphJoints.KeyClosure

namespace HypergraphJoints.Pattern.Configuration
open Finset
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} [∀i,Fintype (L i)] (C : Configuration K H P L)

/-- Theorem 3.1. The point weights sum to the reciprocal of the ambient
factorial. All witnessing tuples satisfy the product inequality, and every
flat satisfies its dimension-dependent allocation bound. -/
theorem theorem3_1 {w : H.Edge→ℝ} (hw : H.Covers w) (hd : 0<d) : KeyInequality C w := by
  apply C.key_of_positive hd _ hw
  intro q covers positive W wp mass
  apply C.key_of_connected W wp mass
  intro S _ _ conn
  exact (C.restrict S).connected_allocation covers hd conn positive

end
end HypergraphJoints.Pattern.Configuration
