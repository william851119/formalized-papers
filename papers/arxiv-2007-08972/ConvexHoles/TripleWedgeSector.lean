import ConvexHoles.TripleWedgeIsland
import ConvexHoles.PolygonSector

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Observation 6 on the island of Claims 22.1–22.2: a point in a
divided quadrilateral's extension sector forces a fifth island point
strictly on the inner side of each of the four directed edges. -/
theorem island_sector_witness {A B M : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (island : HullIsland M (A∪B)) {a b c d s : Space 2}
    (inM : ({a,b,c,d}:Finset _)⊆M) (sv : s∈A∪B)
    (both : (({a,b,c,d}:Finset _)∩A).Nonempty ∧ (({a,b,c,d}:Finset _)∩B).Nonempty)
    (abc : 0<planarOrientation a b c) (abd : 0<planarOrientation a b d)
    (acd : 0<planarOrientation a c d) (bcd : 0<planarOrientation b c d)
    (sector : s∈quadrilateralSector a b c d) :
    ∃p∈M,p∉({a,b,c,d}:Finset _) ∧ 0<planarOrientation a b p ∧ 0<planarOrientation b c p ∧
      0<planarOrientation c d p ∧ 0<planarOrientation d a p := by
  let Q : Finset (Space 2) := {a,b,c,d}
  let F : Finset (Space 2) := {a,b,c,d,s}
  have qf : Q⊆F := by intro x hx; simp only [Q,F,mem_insert,mem_singleton] at hx ⊢; tauto
  have cvF := convex_five_in_sector abc abd acd bcd sector
  have cv : ConvexPosition Q := fun x hx => inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr qf)) ⟨subset_convexHull ℝ _ hx,cvF x (qf hx)⟩
  have vertices {u v w : Space 2} (h : 0<planarOrientation u v w) : u≠v ∧ u≠w ∧ v≠w := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [planarOrientation,mul_comm] at h
  obtain ⟨ab,ac,bc⟩ := vertices abc
  have ad := (vertices abd).2.1
  have bd := (vertices abd).2.2
  have cd := (vertices acd).2.2
  have qcard : Q.card=4 := by simp [Q,ab,ac,ad,bc,bd,cd]
  have interior : ∃p∈M,p∈convInterior (Q:Set _) := by
    by_contra! empty
    have hole := mem_holes.mpr ⟨qcard,inM,cv,Set.disjoint_left.mpr empty⟩
    exact Set.disjoint_left.mp (divided_sector_empty gp no abc abd acd bcd (island.holes 4 hole) both) sv sector
  obtain ⟨p,pm,pi⟩ := interior
  have out : p∉Q := fun mem => extreme_outside_interior (cv p mem) pi
  have pv := island.1 pm
  have pos (u v : Space 2) (uv : u≠v) (uQ : u∈Q) (vQ : v∈Q)
      (nonneg : ∀w∈Q,0≤planarOrientation u v w) : 0<planarOrientation u v p := by
    have nz := orientation_nonzero gp (island.1 (inM uQ)) (island.1 (inM vQ)) pv uv
      (fun e => out (e ▸ uQ)) (fun e => out (e ▸ vQ))
    exact lt_of_le_of_ne (hull_on_left nonneg (interior_subset pi)) nz.symm
  have rot {u v w : Space 2} (h : 0<planarOrientation u v w) :
      0<planarOrientation v w u ∧ 0<planarOrientation w u v := by
    rw [←orientation_cyclic v w u,←orientation_cyclic u v w]
    exact ⟨h,h⟩
  refine ⟨p,pm,out,pos a b ab (by simp [Q]) (by simp [Q]) ?_,
    pos b c bc (by simp [Q]) (by simp [Q]) ?_,pos c d cd (by simp [Q]) (by simp [Q]) ?_,
    pos d a ad.symm (by simp [Q]) (by simp [Q]) ?_⟩
  all_goals
    intro w hw
    simp only [Q,mem_insert,mem_singleton] at hw
    rcases hw with e|e|e|e <;> rw [e] <;>
      first | simp | exact abc.le | exact abd.le | exact acd.le | exact bcd.le |
        exact (rot abc).1.le | exact (rot abd).2.le | exact (rot acd).1.le |
        exact (rot acd).2.le | exact (rot bcd).1.le

end
end ConvexHoles
