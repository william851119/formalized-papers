import ConvexHoles.GenusTwoRanks
import ConvexHoles.DigitalSystem

namespace ConvexHoles

/-- Five rational evaluation places on the genus-two binary curve supply
the (2,5)-sequence in the small-dimensional table. -/
theorem genus_two_five_sequence :
    ∃ X : BinaryExpansion 5, ExactSequence X 2 :=
  ⟨digitalExpansion genusTwoRows, digital_system_sequence genusTwoRows
    (fun m hm k size => genus_two_jet_spans m k hm size)
    (fun m hm => genus_two_jet_independent m hm)⟩

end ConvexHoles
