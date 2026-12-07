import ConvexHoles.PentagonIslands
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ConvexHoles
open Finset
open scoped Classical Topology
noncomputable section

variable {d : ℕ} (E : Space d ≃ₗ[ℝ] Space d)

theorem generalPosition_linear_image (V : Finset (Space d)) (gp : GeneralPosition V) :
    GeneralPosition (V.image E) := by
  intro W small
  let S := W.map E.symm.toAffineEquiv.toAffineMap
  have dim : Module.finrank ℝ S.direction=Module.finrank ℝ W.direction := by
    change Module.finrank ℝ (W.map _).direction=_
    rw [AffineSubspace.map_direction]
    exact E.symm.finrank_map_eq W.direction
  have same (x : Space d) : x∈S ↔ E x∈W := by
    constructor
    · rintro ⟨y,hy,eq⟩
      change E.symm y=x at eq
      rwa [←eq,E.apply_symm_apply]
    · intro hit
      exact ⟨E x,hit,E.symm_apply_apply _⟩
  have eq : (V.image E).filter (·∈W)=(V.filter (·∈S)).image E := by
    ext y
    constructor
    · intro h
      obtain ⟨mem,wy⟩ := mem_filter.mp h
      obtain ⟨x,xv,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xv,(same x).mpr wy⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(same x).mp (mem_filter.mp hx).2⟩
  rw [eq,card_image_of_injective _ E.injective,←dim]
  exact gp S (dim ▸ small)

private theorem hull_image_linear (A : Finset (Space d)) :
    E '' convexHull ℝ (A:Set _)=convexHull ℝ (A.image E:Set _) := by
  rw [Finset.coe_image]
  exact E.toLinearMap.image_convexHull _

theorem convexPosition_linear_image_iff (A : Finset (Space d)) :
    ConvexPosition (A.image E) ↔ ConvexPosition A := by
  have extreme : E '' (convexHull ℝ (A:Set _)).extremePoints ℝ=(convexHull ℝ (A.image E:Set _)).extremePoints ℝ := by
    rw [image_extremePoints,hull_image_linear]
  constructor
  · intro h a ha
    have mem := h (E a) (mem_image_of_mem E ha)
    rw [←extreme] at mem
    exact E.injective.mem_set_image.mp mem
  · intro h y hy
    obtain ⟨a,av,rfl⟩ := mem_image.mp hy
    rw [←extreme]
    exact Set.mem_image_of_mem E (h a av)

theorem isHole_linear_image_iff (V A : Finset (Space d)) :
    IsHole (V.image E) (A.image E) ↔ IsHole V A := by
  have intr : E '' convInterior (A:Set _)=convInterior (A.image E:Set _) := by
    change E.toContinuousLinearEquiv.toHomeomorph '' interior (convexHull ℝ (A:Set _))=_
    rw [Homeomorph.image_interior]
    change interior (E '' convexHull ℝ (A:Set _))=_
    rw [hull_image_linear]
    rfl
  constructor
  · rintro ⟨sub,conv,empty⟩
    refine ⟨?_,(convexPosition_linear_image_iff E A).mp conv,Set.disjoint_left.mpr ?_⟩
    · intro x hx
      obtain ⟨v,hv,e⟩ := mem_image.mp (sub (mem_image_of_mem E hx))
      exact E.injective e ▸ hv
    · intro x hx inside
      apply Set.disjoint_left.mp empty (mem_image_of_mem E hx)
      rw [←intr]
      exact Set.mem_image_of_mem E inside
  · rintro ⟨sub,conv,empty⟩
    refine ⟨image_subset_image sub,(convexPosition_linear_image_iff E A).mpr conv,Set.disjoint_left.mpr ?_⟩
    intro y hv inside
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [←intr] at inside
    exact Set.disjoint_left.mp empty hx (E.injective.mem_set_image.mp inside)

end
end ConvexHoles
