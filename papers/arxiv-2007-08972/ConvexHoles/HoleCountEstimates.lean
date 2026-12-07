import ConvexHoles.PlanarTriangles
import ConvexHoles.PlanarQuadrilaterals

namespace ConvexHoles
open Filter
noncomputable section

/-- For every d≥2 there are Ω(n^d) holes with d+1 vertices. -/
theorem simplex_hole_count {d : ℕ} (hd : 2≤d) : HoleCountLower d (d+1) d 0 := by
  have planar : HoleCountLower 2 3 2 0 := by simpa [HoleCountLower] using planar_triangle_count
  convert holeCountLower_iterate (by decide : 0<2) (le_refl _) planar (d-2) using 1 <;> omega

/-- For every d≥2 there are Ω(n^d) holes with d+2 vertices. -/
theorem d_plus_two_hole_count {d : ℕ} (hd : 2≤d) : HoleCountLower d (d+2) d 0 := by
  have planar : HoleCountLower 2 4 2 0 := by simpa [HoleCountLower] using planar_quadrilateral_count
  convert holeCountLower_iterate (by decide : 0<2) (le_refl _) planar (d-2) using 1 <;> omega

/-- The cited planar five-hole bound implies the logarithmic §3 estimate in every dimension. -/
theorem d_plus_three_from_pentagons {d : ℕ} (hd : 2≤d)
    (pentagons : HoleCountLower 2 5 1 (4/5)) : HoleCountLower d (d+3) (d-1) (4/5) := by
  convert holeCountLower_iterate (by decide : 0<2) (by norm_num) pentagons (d-2) using 1 <;> omega

/-- The cited six-hole guarantee implies the §3 estimate for holes with d+4 vertices. -/
theorem d_plus_four_from_hexagons {d : ℕ} (hd : 2≤d) (hexagons : 6≤guaranteedSize 2) :
    HoleCountLower d (d+4) (d-1) 0 := by
  have planar := holeCountLower_of_linear (by decide : 0<2) (by decide : 0<6) hexagons
  convert holeCountLower_iterate (by decide : 0<2) (le_refl _) planar (d-2) using 1 <;> omega

end
end ConvexHoles
