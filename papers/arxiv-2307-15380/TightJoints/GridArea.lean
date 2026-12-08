import TightJoints.Grid
import KKEntropy.Joints.PolytopeArea

namespace TightJoints.Grid
open KKEntropy.Joints MeasureTheory Set
noncomputable section

theorem planar_volume (r : ℝ) :
    polyVolume (grid.beta weight origin) r=volume.real (sectionPolygon 1 r (1/4) (1/2)) := by
  let e := (MeasurableEquiv.finTwoArrow : (Fin 2→ℝ)≃ᵐℝ×ℝ).symm
  have keep : MeasurePreserving e := (volume_preserving_finTwoArrow ℝ).symm _
  have pre : e ⁻¹' S (grid.beta weight origin) r=sectionPolygon 1 r (1/4) (1/2) := by
    ext z
    have coord (i : Fin 2) : e z i=(![z.1,z.2] : Fin 2→ℝ) i := by fin_cases i <;> rfl
    simp only [computed_beta,mem_preimage,S,mem_setOf_eq,sectionPolygon,Fin.forall_fin_two,Fin.sum_univ_two,coord]
    change ((0≤z.1 ∧ 0≤z.2) ∧ z.1+z.2≤r ∧
      z.1+1/4*(z.1+z.2-z.1)≤1/4 ∧ z.2+1/2*(z.1+z.2-z.2)≤1/2) ↔ _
    simp [and_assoc]
  rw [polyVolume,measureReal_def,←keep.measure_preimage (isClosed_S _ _).measurableSet.nullMeasurableSet,pre]
  rfl

theorem predicted_small_area : polyVolume (grid.beta weight origin) (1/10)=1/200 := by
  rw [planar_volume,section_area (by norm_num) (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num [capArea,corner,min_def,max_def]

theorem predicted_full_area : polyVolume (grid.beta weight origin) 1=5/56 := by
  rw [planar_volume,full_area (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

end
end TightJoints.Grid
