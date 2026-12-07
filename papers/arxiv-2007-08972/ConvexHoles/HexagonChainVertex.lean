import ConvexHoles.HexagonLayersData
import ConvexHoles.SignatureWedges

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- An exposed inner vertex stays exposed after adding any points on
the interior side of both incident chain edges. -/
theorem chain_vertex {S K : Finset Pt} {l p r : Pt} (conv : ConvexPosition K)
    (lk : l∈K) (pk : p∈K) (rk : r∈K) (ps : p∈S) (turn : 0<planarOrientation l p r)
    (side : ∀z∈S,z∉K → 0<planarOrientation l p z ∧ 0<planarOrientation p r z) :
    p∈(convexHull ℝ (S:Set Pt)).extremePoints ℝ := by
  have outside := (extreme_iff_not_in_erase pk).mp (conv p pk)
  obtain ⟨f,t,small,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((K.erase p):Set Pt)) ((K.erase p).finite_toSet.isClosed_convexHull ℝ) outside
  have lt {z} (zk : z∈K) (zp : z≠p) := (small z (subset_convexHull ℝ _ (mem_erase.mpr ⟨zp,zk⟩))).trans high
  have lp : l≠p := by rintro rfl; simpa [planarOrientation] using turn
  have rp : r≠p := by rintro rfl; simpa using turn
  apply vertex_of_strict_max S f.toLinearMap.toAffineMap ps
  intro z zs zp
  by_cases zk : z∈K
  · exact lt zk zp
  obtain ⟨left,right⟩ := side z zs zk
  have angle := orientation_cyclic l p r ▸ turn
  have toLeft := orientation_cyclic l p z ▸ left
  obtain ⟨a,b,ha,hb,e⟩ := (mem_wedge_iff_sides angle).mpr ⟨right.le,toLeft.le⟩
  have non : 0<a ∨ 0<b := by
    by_contra! both
    simp [le_antisymm both.1 ha,le_antisymm both.2 hb] at e
    exact zp e
  have eval := congrArg f e
  simp only [map_add,map_smul,map_sub,smul_eq_mul] at eval
  change f z<f p
  have ra := lt rk rp
  have la := lt lk lp
  rcases non with first|last
  · nlinarith only [eval,mul_neg_of_pos_of_neg first (sub_neg.mpr ra),
      mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr la.le)]
  · nlinarith only [eval,mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr ra.le),
      mul_neg_of_pos_of_neg last (sub_neg.mpr la)]

end
end ConvexHoles.Hexagon
