import KKEntropy.Joints.Coordinates
import KKEntropy.Joints.Incidence

namespace TightJoints.Structural
open Kakeya KKEntropy.Joints Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} (C : Configuration K P L d)

/-- The geometric line represented by a line label of the configuration. -/
def lineSet (l : L) : Set (Fin d→K) := Set.range (fun t : K => C.base l+t • C.direction l)

/-- The hyperplane through p spanned by its marked directions other than i.
In the marked affine coordinate chart it is the coordinate hyperplane xᵢ=0. -/
def planeAt (p : P) (i : Fin d) : Set (Fin d→K) := {x | (C.chart p).symm x i=0}

theorem planeAt_injective (p : P) : Function.Injective (planeAt C p) := by
  intro i j eq
  by_contra ne
  let e : Fin d→K := axis i
  have mem : C.chart p e∈planeAt C p j := by simp [planeAt,e,axis,Ne.symm ne]
  rw [←eq] at mem
  simp [planeAt,e,axis] at mem

def pointPlanes (p : P) := univ.image (planeAt C p)

def linePlanes (p : P) (i : Fin d) := (univ.erase i).image (planeAt C p)

@[simp] theorem pointPlanes_card (p : P) : (pointPlanes C p).card=d := by
  simp [pointPlanes,card_image_of_injective _ (planeAt_injective C p)]

@[simp] theorem linePlanes_card (p : P) (i : Fin d) : (linePlanes C p i).card=d-1 := by
  simp [linePlanes,card_image_of_injective _ (planeAt_injective C p)]

theorem erase_plane (p : P) (i : Fin d) :
    (pointPlanes C p).erase (planeAt C p i)=linePlanes C p i :=
  (image_erase (planeAt_injective C p) ..).symm

theorem vertex_intersection (p : P) : ⋂₀ (pointPlanes C p : Set (Set (Fin d→K))) = {C.point p} := by
  ext x
  change (∀ H∈pointPlanes C p,x∈H) ↔ x=C.point p
  constructor
  · intro h
    have origin : (C.chart p).symm x=0 := funext fun i => h _ (mem_image_of_mem _ (mem_univ i))
    simpa using congrArg (C.chart p) origin
  · rintro rfl H hH
    obtain ⟨i,_,rfl⟩ := mem_image.mp hH
    change (C.chart p).symm (C.point p) i=0
    exact congrFun (by rw [←C.chart_zero p,AffineEquiv.symm_apply_apply] : (C.chart p).symm (C.point p) = 0) i

theorem pointPlanes_injective : Function.Injective (pointPlanes C) := by
  intro p p' eq
  apply C.distinct
  exact Set.singleton_injective (by rw [←vertex_intersection C,←vertex_intersection C,eq])

theorem lineSet_at (p : P) (i : Fin d) :
    lineSet C (C.pick p i) = Set.range (fun t : K => C.chart p (linePoint 0 (axis i) t)) := by
  obtain ⟨a,ha⟩ := C.incident p i
  ext x
  constructor <;> rintro ⟨b,rfl⟩
  · refine ⟨b-a,?_⟩
    dsimp only
    rw [C.chart_axis,ha,add_assoc,←add_smul]
    simp
  · refine ⟨a+b,?_⟩
    dsimp only
    rw [C.chart_axis,ha,add_smul,add_assoc]

theorem line_intersection (p : P) (i : Fin d) :
    ⋂₀ (linePlanes C p i : Set (Set (Fin d→K))) = lineSet C (C.pick p i) := by
  ext x
  rw [lineSet_at C p i]
  change (∀ H∈linePlanes C p i,x∈H) ↔ _
  constructor
  · intro h
    let y := (C.chart p).symm x
    refine ⟨y i,?_⟩
    have coord : linePoint 0 (axis i) (y i)=y := by
      funext j
      by_cases e : j=i
      · subst j; simp [linePoint,axis]
      · have hz : y j=0 := h _ (mem_image_of_mem _ (mem_erase.mpr ⟨e,mem_univ _⟩))
        simp [linePoint,axis,e,hz]
    simp [coord,y]
  · rintro ⟨t,rfl⟩ H hH
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hH
    have h := (mem_erase.mp hj).1
    change (C.chart p).symm (C.chart p (linePoint 0 (axis i) t)) j=0
    simp [linePoint,axis,h]

/-- Definition 4.1, in the local hyperplane families of two joints on a common
marked line. Each family has exactly d−1 elements and their intersection is that line. -/
def ShareAll : Prop := ∀ p q i j,C.pick p i=C.pick q j → linePlanes C p i=linePlanes C q j

end
end TightJoints.Structural
