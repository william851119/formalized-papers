import ConvexHoles.VerifiedSigns.L10S10R0.Part05
import ConvexHoles.HarborthGeometry

namespace ConvexHoles

/-- Every ten-point table satisfying the ordered four-point constraints
contains an empty pentagon. -/
theorem ABH.L10S10R0.Proof.finite : UncoloredFive 10 :=
  uncolored_of_no_counterexample ABH.L10S10R0.Proof.refute

/-- The five-versus-five base case used in the critical-island reduction. -/
theorem both_five_divided : BothFiveDivided :=
  both_five_of_harborth ABH.L10S10R0.Proof.finite

end ConvexHoles
