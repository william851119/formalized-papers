import ConvexHoles.CriticalOuter
import ConvexHoles.SignatureTransport

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem extreme_linear_iff (E : Space 2 ≃ₗ[ℝ] Space 2) (A : Finset (Space 2)) (x : Space 2) :
    E x∈(convexHull ℝ (A.image E:Set _)).extremePoints ℝ ↔ x∈(convexHull ℝ (A:Set _)).extremePoints ℝ := by
  have eq : E '' (convexHull ℝ (A:Set _)).extremePoints ℝ=(convexHull ℝ (A.image E:Set _)).extremePoints ℝ := by
    rw [image_extremePoints,Finset.coe_image]
    exact congrArg (Set.extremePoints ℝ) (E.toLinearMap.image_convexHull _)
  rw [←eq]
  exact E.injective.mem_set_image

theorem outer_linear_image (E : Space 2 ≃ₗ[ℝ] Space 2) (A B : Finset (Space 2)) :
    outerIn (A.image E) (B.image E)=(outerIn A B).image E := by
  ext y
  obtain ⟨x,rfl⟩ := E.surjective y
  simp only [outerIn,mem_filter,←Finset.image_union,extreme_linear_iff,mem_image]
  constructor
  · rintro ⟨⟨a,aa,eq⟩,ex⟩
    exact ⟨x,⟨E.injective eq ▸ aa,ex⟩,rfl⟩
  · rintro ⟨a,⟨aa,ex⟩,eq⟩
    exact ⟨⟨a,aa,eq⟩,E.injective eq ▸ ex⟩

theorem critical_linear_image (E : Space 2 ≃ₗ[ℝ] Space 2) {A B : Finset (Space 2)}
    (crit : CriticalSplit A B) : CriticalSplit (A.image E) (B.image E) := by
  intro p mem extreme
  rw [←Finset.image_union] at mem extreme
  obtain ⟨x,xm,rfl⟩ := mem_image.mp mem
  have result := crit x xm ((extreme_linear_iff E (A∪B) x).mp extreme)
  rw [←Finset.image_erase E.injective,←Finset.image_erase E.injective,
    convexPosition_linear_image_iff,convexPosition_linear_image_iff]
  exact result

theorem divided_holes_linear (E : Space 2 ≃ₗ[ℝ] Space 2) {A B : Finset (Space 2)}
    (ex : (dividedHoles A B).Nonempty) : (dividedHoles (A.image E) (B.image E)).Nonempty := by
  obtain ⟨H,hh⟩ := ex
  obtain ⟨cert,left,right⟩ := mem_filter.mp hh
  obtain ⟨five,hole⟩ := mem_holes.mp cert
  have img := (isHole_linear_image_iff E (A∪B) H).mpr hole
  rw [Finset.image_union] at img
  have lift {S : Finset (Space 2)} (m : (H∩S).Nonempty) : (H.image E ∩ S.image E).Nonempty := by
    obtain ⟨p,pm⟩ := m
    exact ⟨E p,mem_inter.mpr ⟨mem_image_of_mem E (mem_inter.mp pm).1,mem_image_of_mem E (mem_inter.mp pm).2⟩⟩
  exact ⟨H.image E,mem_filter.mpr ⟨mem_holes.mpr ⟨(card_image_of_injective _ E.injective).trans five,img⟩,
    lift left,lift right⟩⟩

theorem no_divided_holes_linear (E : Space 2 ≃ₗ[ℝ] Space 2) {A B : Finset (Space 2)}
    (no : ¬(dividedHoles A B).Nonempty) : ¬(dividedHoles (A.image E) (B.image E)).Nonempty := by
  intro yes
  have revert := divided_holes_linear E.symm yes
  simpa [Finset.image_image,Function.comp_def,no] using revert

end
end ConvexHoles
