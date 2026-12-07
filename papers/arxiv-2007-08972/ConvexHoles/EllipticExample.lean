import ConvexHoles.EllipticSeparation
import ConvexHoles.DigitalSystem

namespace ConvexHoles

/-- The four affine rational points of y²+y=x³+x furnish the binary
(1,4)-sequence of the low-dimensional bound. -/
theorem elliptic_four_sequence :
    ∃ X : BinaryExpansion 4, ExactSequence X 1 :=
  ⟨digitalExpansion ellipticRows, digital_system_sequence ellipticRows
    (fun m hm k hsum => elliptic_jet_spans m k hm hsum)
    (fun m _ => elliptic_jet_independent m)⟩

end ConvexHoles
