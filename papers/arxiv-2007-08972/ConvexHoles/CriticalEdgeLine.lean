import ConvexHoles.SignatureTriangles
import Mathlib.Analysis.Convex.KreinMilman

namespace ConvexHoles
open Set
open scoped Classical
noncomputable section

/-- A zero oriented area puts the third point on the whole affine line. -/
theorem zero_orientation_lineMap {a b x : Space 2} (ne : a≠b)
    (zero : planarOrientation a b x=0) : ∃ t : ℝ, AffineMap.lineMap a b t=x := by
  change (b 0-a 0)*(x 1-a 1)-(b 1-a 1)*(x 0-a 0)=0 at zero
  by_cases h : b 0-a 0=0
  · have hz : b 1-a 1≠0 := by
      intro h1
      apply ne
      ext i
      fin_cases i
      · change a 0=b 0
        linarith
      · change a 1=b 1
        linarith
    refine ⟨(x 1-a 1)/(b 1-a 1),?_⟩
    ext i
    rw [AffineMap.lineMap_apply_module']
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    fin_cases i <;> dsimp <;> field_simp [hz] <;> nlinarith
  · refine ⟨(x 0-a 0)/(b 0-a 0),?_⟩
    ext i
    rw [AffineMap.lineMap_apply_module']
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    fin_cases i <;> dsimp <;> field_simp [h] <;> nlinarith

/-- The segment between two distinct extreme points is the whole intersection
of the convex set with their affine line. -/
theorem extreme_line_parameter {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {a b : E} (ne : a≠b) (ae : a∈K.extremePoints ℝ)
    (be : b∈K.extremePoints ℝ) {t : ℝ} (inside : AffineMap.lineMap a b t∈K) :
    t∈Icc (0:ℝ) 1 := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a b
  have aa : l 0=a := AffineMap.lineMap_apply_zero ..
  have bb : l 1=b := AffineMap.lineMap_apply_one ..
  have inj : Function.Injective l := AffineMap.lineMap_injective ℝ ne
  constructor
  · by_contra! low
    have seg : (0:ℝ)∈segment ℝ t 1 := by rw [segment_eq_Icc (by linarith : t≤1)]; exact ⟨low.le,zero_le_one⟩
    have image : l 0 ∈ l '' segment ℝ t 1 := mem_image_of_mem l seg
    rw [image_segment,aa,bb] at image
    have ends := (mem_extremePoints_iff_forall_segment.mp ae).2 (l t) inside b
      ((mem_extremePoints_iff_forall_segment.mp be).1) image
    exact ends.elim (fun h => (ne_of_lt low) (inj (h.trans aa.symm))) (fun h => ne h.symm)
  · by_contra! high
    have seg : (1:ℝ)∈segment ℝ 0 t := by rw [segment_eq_Icc (by linarith : 0≤t)]; exact ⟨zero_le_one,high.le⟩
    have image : l 1 ∈ l '' segment ℝ 0 t := mem_image_of_mem l seg
    rw [image_segment,aa,bb] at image
    have ends := (mem_extremePoints_iff_forall_segment.mp be).2 a
      ((mem_extremePoints_iff_forall_segment.mp ae).1) (l t) inside image
    exact ends.elim ne (fun h => (ne_of_gt high) (inj (h.trans bb.symm)))

/-- If all points of the second color lie strictly beyond both extreme
points in a separating direction, their entire hull misses the line. -/
theorem extreme_line_avoids_separated_hull {A B : Finset (Space 2)} {a b : Space 2}
    (aa : a∈A) (ba : b∈A) (ne : a≠b)
    (ae : a∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ)
    (be : b∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ)
    (h : Space 2 →ᵃ[ℝ] ℝ) (apart : ∀x∈A,∀y∈B,h x<h y) {x : Space 2}
    (inB : x∈convexHull ℝ (B : Set _)) : planarOrientation a b x ≠ 0 := by
  intro zero
  obtain ⟨t,rfl⟩ := zero_orientation_lineMap ne zero
  have included := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (Finset.subset_union_right (s₁:=A) (s₂:=B))) inB
  obtain ⟨lo,hi⟩ := extreme_line_parameter ne ae be included
  have higher (w : Space 2) (wa : w∈A) : h w<h (AffineMap.lineMap a b t) := by
    have sub : (B : Set (Space 2)) ⊆ h ⁻¹' Ioi (h w) := fun y hy => apart w wa y hy
    exact convexHull_min sub (Convex.affine_preimage h (convex_Ioi _)) inB
  have A' := higher a aa
  have B' := higher b ba
  rw [h.apply_lineMap,AffineMap.lineMap_apply_ring] at A' B'
  rcases le_total (h a) (h b) with hab|hba
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hab)]
  · nlinarith [mul_nonneg lo (sub_nonneg.mpr hba)]

end
end ConvexHoles
