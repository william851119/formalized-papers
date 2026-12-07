import ConvexHoles.PentagonStructure
import ConvexHoles.CertifiedSmallCases
import ConvexHoles.PentagonGrowth
import ConvexHoles.HoleCountEstimates

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section


/-- Aichholzer et al., Theorem 2. Two separated nonconvex color classes of
at least five points each in general position have a divided empty pentagon. -/
theorem divided_pentagon : DividedPentagon :=
  divided_pentagon_of_critical both_five_divided ABH.L14S5R6.Proof.finite
    (large_critical_divided ABH.L16S6R5.Proof.finite ABH.L17S6R4.Proof.finite ABH.L15S5R5.Proof.finite)

/-- The planar estimate used in §3, including the logarithmic factor. -/
theorem planar_pentagon_lower : HoleCountLower 2 5 1 (4/5) :=
  pentagon_source_lower divided_pentagon

/-- The §3 count of holes with d+3 vertices in every dimension d≥2. -/
theorem d_plus_three_hole_count {d : ℕ} (hd : 2≤d) :
    HoleCountLower d (d+3) (d-1) (4/5) :=
  d_plus_three_from_pentagons hd planar_pentagon_lower

end
end ConvexHoles
