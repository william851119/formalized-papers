import KKEntropy.FlatCountsAmbient

namespace KKEntropy.Questions
open FlatCounts

/-- Tidor–Yu–Zhao's estimate for three planes spanning six dimensions. -/
theorem three_planes_estimate : ThreePlanesEstimate :=
  three_planes_of_spanning (polynomial_spanning _ (fun _ => by decide) rfl)

/-- Tidor–Yu–Zhao's estimate for a plane and two lines spanning four dimensions. -/
theorem two_lines_plane_estimate : TwoLinesPlaneEstimate :=
  mixed_of_spanning (polynomial_spanning _ (by decide) rfl)

/-- The upper bound recorded after Question 5.1, via the affine flats
defined by the four-uniform family. -/
theorem question5_1_via_flats : Question5_1Bound (10/3) :=
  question5_1_of_planes three_planes_estimate

/-- The flat-joints upper bound recorded after Question 5.2. -/
theorem question5_2_via_flats : Question5_2Bound 3 :=
  question5_2_of_flats two_lines_plane_estimate

end KKEntropy.Questions
