import ConvexHoles.HexagonCap
import ConvexHoles.HexagonFan

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

private theorem base_hole {V : Finset Pt} (gp : GeneralPosition V) {a c : Pt}
    (av : a∈V) (cv : c∈V) (ac : a≠c) : IsHole V {a,c} := by
  let G : Finset Pt := {a,c}
  have sub : G⊆V := by intro x hx; rcases mem_insert.mp hx with rfl|h; exact av; exact mem_singleton.mp h ▸ cv
  have extreme := Valtr.small_convex_position gp sub (by simp [G,ac])
  have flat : (G:Set Pt)⊆(orientationHeight a c) ⁻¹' {0} := by
    intro x hx
    change x∈({a,c}:Finset Pt) at hx
    rcases mem_insert.mp hx with rfl|h
    · simp
    · rw [mem_singleton.mp h]; simp
  have all := convexHull_min flat ((convex_singleton (0:ℝ)).affine_preimage (orientationHeight a c))
  refine ⟨sub,extreme,Set.disjoint_left.mpr ?_⟩
  intro x hx inside
  have eq : planarOrientation a c x=0 := by
    have h : orientationHeight a c x∈({0}:Set ℝ) := all (interior_subset inside)
    simpa using h
  have notIn : x∉G := fun h => extreme_outside_interior (extreme x h) inside
  have xa : a≠x := fun e => notIn (e ▸ mem_insert_self a {c})
  have xc : c≠x := fun e => notIn (e ▸ mem_insert_of_mem (mem_singleton_self c))
  exact orientation_nonzero gp av cv hx ac xa xc eq

/-- In every fan triangle based on an edge, there is an actual empty
triangle with the same base and an apex inside the given triangle. -/
theorem empty_apex {V : Finset Pt} (gp : GeneralPosition V) {a c d : Pt}
    (av : a∈V) (cv : c∈V) (dv : d∈V) (area : 0<planarOrientation a c d) :
    ∃b∈V,b∈convexHull ℝ ({a,c,d}:Set Pt) ∧ 0<planarOrientation a c b ∧
      IsHole V ({a,b,c}:Finset Pt) := by
  have ac : a≠c := by intro e; simp [e,planarOrientation] at area
  have da : d≠a := by intro e; simp [e] at area
  have dc : d≠c := by intro e; simp [e] at area
  have sub : insert d ({a,c}:Finset Pt)⊆V := insert_subset dv (base_hole gp av cv ac).1
  obtain ⟨b,bv,out,hole,inside⟩ := extend_hole gp (base_hole gp av cv ac) dv (by simp [da,dc])
    (Valtr.small_convex_position gp sub (by simp [da,dc,ac]))
  have eq : ((↑(insert d ({a,c}:Finset Pt))):Set Pt)={a,c,d} := by ext z; simp; tauto
  have triangle : b∈convexHull ℝ ({a,c,d}:Set Pt) := eq ▸ inside
  have sides := (mem_triangle_iff_sides area).mp triangle
  have ne := orientation_nonzero gp av cv bv ac (fun eq => out (eq ▸ mem_insert_self a {c}))
    (fun eq => out (eq ▸ mem_insert_of_mem (mem_singleton_self c)))
  refine ⟨b,bv,triangle,lt_of_le_of_ne sides.1 ne.symm,?_⟩
  rwa [Finset.insert_comm] at hole

end
end ConvexHoles.Hexagon
