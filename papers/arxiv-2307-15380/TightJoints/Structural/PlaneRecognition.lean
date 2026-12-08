import TightJoints.Structural.ChartTransition
import TightJoints.Structural.Hyperplanes
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

namespace TightJoints.Structural
open Kakeya KKEntropy.Joints Finset Module
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} (C : Configuration K P L d)

theorem chart_expansion (p : P) (z : Fin d→K) :
    C.chart p z=(∑j,z j • C.direction (C.pick p j))+C.point p := by
  rw [affine_at,C.chart_zero]
  congr 1
  have decomp : (∑j,z j • (axis j : Fin d→K))=z := by
    ext i; simp [axis,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  nth_rw 1 [←decomp]
  simp only [map_sum,map_smul,axis_image]

/-- A codimension-one flat through the marked point is determined by its
d−1 specified tangent directions. -/
theorem recognizes_plane (p : P) (i : Fin d) (H : AffineSubspace K (Fin d→K))
    (pt : C.point p∈H) (proper : Module.finrank K H.direction<d)
    (dirs : ∀j,j≠i → C.direction (C.pick p j)∈H.direction) : planeAt C p i=H := by
  classical
  have bad : C.direction (C.pick p i)∉H.direction := by
    intro includes
    have all : ∀j,C.direction (C.pick p j)∈H.direction := fun j => by
      by_cases eq : j=i
      · simpa [eq] using includes
      · exact dirs j eq
    have sub : Submodule.span K (Set.range (fun j => C.direction (C.pick p j)))≤H.direction :=
      Submodule.span_le.mpr (fun _ ⟨j,eq⟩ => eq ▸ all j)
    have le := Submodule.finrank_mono sub
    rw [finrank_span_eq_card (C.independent p),Fintype.card_fin] at le
    omega
  ext x
  obtain ⟨z,rfl⟩ := (C.chart p).surjective x
  change (C.chart p).symm (C.chart p z) i=0 ↔ C.chart p z∈H
  rw [AffineEquiv.symm_apply_apply,←AffineSubspace.vsub_right_mem_direction_iff_mem pt,
    chart_expansion]
  change z i=0 ↔ (∑ j,z j • C.direction (C.pick p j))+C.point p-C.point p∈H.direction
  rw [add_sub_cancel_right,←sum_erase_add _ _ (mem_univ i)]
  have rest : ∑j∈univ.erase i,z j • C.direction (C.pick p j) ∈ H.direction :=
    Submodule.sum_mem _ fun j hj => H.direction.smul_mem _ (dirs j (mem_erase.mp hj).1)
  rw [Submodule.add_mem_iff_right _ rest]
  constructor
  · rintro eq; simp [eq]
  · intro h
    by_contra ne
    exact bad ((Submodule.smul_mem_iff _ ne).mp h)

end
end TightJoints.Structural
