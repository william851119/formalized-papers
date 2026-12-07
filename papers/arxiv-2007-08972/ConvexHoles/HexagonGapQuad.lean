import ConvexHoles.HexagonOppositeSectors

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The quadrilateral bounded by consecutive outer and inner edges has
no ambient point inside when the two outer vertices are beyond the inner
edge. This applies to a vacant fan sector. -/
theorem gap_quadrilateral {U V : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V U)
    {u v c e : Pt} (um : u∈layer U) (vm : v∈layer U) (cm : c∈core U) (em : e∈core U)
    (outer : 0<planarOrientation u v c ∧ 0<planarOrientation u v e)
    (inner : planarOrientation c e u<0 ∧ planarOrientation c e v<0)
    (back : ∀z∈core U,0≤planarOrientation c e z) :
    IsHole V ({v,e,c,u}:Finset Pt) := by
  let Q : Finset Pt := {v,e,c,u}
  let p : Fin 4→Pt := ![v,e,c,u]
  have vec : 0<planarOrientation v e c := by rw [←orientation_cyclic]; rw [orientation_swap]; exact neg_pos.mpr inner.2
  have veu : 0<planarOrientation v e u := (orientation_cyclic u v e) ▸ outer.2
  have vcu : 0<planarOrientation v c u := (orientation_cyclic u v c) ▸ outer.1
  have ecu : 0<planarOrientation e c u := by
    rw [orientation_cyclic,orientation_swap]; exact neg_pos.mpr inner.1
  have turns : PositiveTurns p := by
    intro i j k ij jk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | (exfalso; revert jk ij; decide) | assumption
  have cv := convex_of_positive_turns (by decide) p (injective_of_turns (by decide) turns) turns
  have eq : univ.image p=Q := by ext x; simp [p,Q,Fin.univ_succ,eq_comm,or_assoc]
  rw [eq] at cv
  have sub : Q⊆U := by
    intro z hz
    have cases : z=v ∨ z=e ∨ z=c ∨ z=u := by simpa [Q] using hz
    rcases cases with rfl|rfl|rfl|rfl
    · exact (mem_filter.mp vm).1
    · exact (mem_sdiff.mp em).1
    · exact (mem_sdiff.mp cm).1
    · exact (mem_filter.mp um).1
  refine ⟨sub.trans island.1,cv,Set.disjoint_left.mpr ?_⟩
  intro x xv inside
  have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub)
  have corex : x∈core U := mem_sdiff.mpr ⟨island.2 x xv (hull (interior_subset inside)),fun h =>
    extreme_outside_interior (mem_filter.mp h).2 (interior_mono hull inside)⟩
  have ne : x∉Q := fun h => extreme_outside_interior (cv x h) inside
  have cx : c≠x := fun eq => ne (eq ▸ (by simp [Q] : c∈Q))
  have ex : e≠x := fun eq => ne (eq ▸ (by simp [Q] : e∈Q))
  have ce : c≠e := by intro eq; simp [eq] at vec
  have nz := orientation_nonzero gp (island.1 (mem_sdiff.mp cm).1) (island.1 (mem_sdiff.mp em).1) xv ce cx ex
  have neg : 0≤planarOrientation e c x := by
    apply hull_on_left _ (interior_subset inside)
    intro z hz
    have cases : z=v ∨ z=e ∨ z=c ∨ z=u := by simpa [Q] using hz
    rcases cases with rfl|rfl|rfl|rfl
    · rw [←orientation_cyclic]; exact vec.le
    · simp
    · simp
    · exact ecu.le
  rw [orientation_cyclic,orientation_swap] at neg
  linarith [lt_of_le_of_ne (back x corex) nz.symm]

/-- The wedge of a vacant fan triangle cannot leave an outer point
covered only by the four-sector. A sector across each edge of the
empty quadrilateral would produce six ambient vertices. -/
theorem vacant_four_sector {U V : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V U)
    {u v c e l r d x : Pt} (um : u∈layer U) (vm : v∈layer U) (cm : c∈core U) (em : e∈core U)
    (outer : 0<planarOrientation u v c ∧ 0<planarOrientation u v e)
    (inner : planarOrientation c e u<0 ∧ planarOrientation c e v<0)
    (back : ∀z∈core U,0≤planarOrientation c e z)
    (dSector : d∈quadrilateralSector c u v e) (dv : d∈V) (xv : x∈V) (xU : x∉U)
    (cone : InCone d u v x) (middle : x∈quadrilateralSector v r l u)
    (left : c∈convexHull ℝ ({d,l,u}:Set Pt)) (right : e∈convexHull ℝ ({d,r,v}:Set Pt)) :
    ∃H : Finset Pt,H.card=6 ∧ IsHole V H := by
  obtain ⟨vx,vu,ux⟩ := middle
  have fl : 0≤planarOrientation u x c := by
    apply hull_on_left _ left
    rintro z (rfl|rfl|eq)
    · rw [←orientation_cyclic]; exact cone.1.le
    · rw [←orientation_cyclic]; exact ux.le
    · simp [Set.mem_singleton_iff.mp eq]
  have fr : 0≤planarOrientation x v e := by
    apply hull_on_left _ right
    rintro z (rfl|rfl|eq)
    · rw [←orientation_cyclic]; exact cone.2.le
    · rw [orientation_cyclic]; exact vx.le
    · simp [Set.mem_singleton_iff.mp eq]
  have cu : c≠u := fun eq => (mem_sdiff.mp cm).2 (eq ▸ um)
  have ve : v≠e := fun eq => (mem_sdiff.mp em).2 (eq ▸ vm)
  have strict (p t : Pt) (pu : p∈U) (tu : t∈U) (pt : p≠t) (weak : 0≤planarOrientation p t x) :
      0<planarOrientation p t x := lt_of_le_of_ne weak (orientation_nonzero gp (island.1 pu) (island.1 tu) xv pt
      (fun eq => xU (eq ▸ pu)) (fun eq => xU (eq ▸ tu))).symm
  have sector : x∈quadrilateralSector v e c u := ⟨strict v e (mem_filter.mp vm).1 (mem_sdiff.mp em).1 ve
    ((orientation_cyclic x v e) ▸ fr),vu,strict c u (mem_sdiff.mp cm).1 (mem_filter.mp um).1 cu
    ((orientation_cyclic c u x).symm ▸ fl)⟩
  have vec : 0<planarOrientation v e c := by rw [←orientation_cyclic]; rw [orientation_swap]; exact neg_pos.mpr inner.2
  have ecu : 0<planarOrientation e c u := by rw [orientation_cyclic,orientation_swap]; exact neg_pos.mpr inner.1
  exact opposite_extensions gp vec ((orientation_cyclic u v e) ▸ outer.2) ((orientation_cyclic u v c) ▸ outer.1)
    ecu (gap_quadrilateral gp island um vm cm em outer inner back) xv dv sector dSector

end
end ConvexHoles.Hexagon
