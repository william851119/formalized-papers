import Spread.Spreadness
import Mathlib.Algebra.BigOperators.Fin

namespace Spread
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {d r : ℕ} {ι : Type*} [Fintype ι]

structure Line (F : Type*) [Field F] (d : ℕ) where
  origin : Fin d → F
  direction : Fin d → F
  nonzero : direction ≠ 0

def Line.atParam (l : Line F d) (t : F) (j : Fin d) : F := l.origin j+t*l.direction j

/-- A nonzero coefficient is chosen to chart the affine equation by its other coordinates. -/
structure Plane (F : Type*) [Field F] (r : ℕ) where
  normal : Fin (r+1) → F
  offset : F
  axis : Fin (r+1)
  pivot : normal axis ≠ 0

def pairing {R : Type*} [CommSemiring R] (a x : Fin d → R) : R := ∑ j,a j*x j

def Plane.carrier (H : Plane F r) : Set (Fin (r+1) → F) := {x | pairing H.normal x=H.offset}

def Plane.chart (H : Plane F r) (x : Fin (r+1) → F) (j : Fin r) := x (H.axis.succAbove j)

def Plane.fromChart (H : Plane F r) (y : Fin r → F) : Fin (r+1) → F :=
  H.axis.insertNth ((H.offset-∑ j,H.normal (H.axis.succAbove j)*y j)/H.normal H.axis) y

theorem Plane.fromChart_mem (H : Plane F r) (y : Fin r → F) : H.fromChart y ∈ H.carrier := by
  change (∑ j,H.normal j*H.fromChart y j)=_
  rw [Fin.sum_univ_succAbove _ H.axis]
  simp only [Plane.fromChart,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  field_simp [H.pivot]
  ring

def Plane.chartEquiv (H : Plane F r) : H.carrier ≃ (Fin r → F) where
  toFun x := H.chart x.val
  invFun y := ⟨H.fromChart y,H.fromChart_mem y⟩
  right_inv y := by funext i; simp [Plane.chart,Plane.fromChart]
  left_inv x := by
    apply Subtype.ext
    have hx := x.property
    change (∑ j,H.normal j*x.val j)=H.offset at hx
    rw [Fin.sum_univ_succAbove _ H.axis] at hx
    have axis : (H.offset-∑ j,H.normal (H.axis.succAbove j)*H.chart x.val j)/H.normal H.axis=x.val H.axis := by
      apply (div_eq_iff H.pivot).mpr
      dsimp [Plane.chart]
      linear_combination -hx
    change H.axis.insertNth _ (H.chart x.val)=x.val
    rw [axis]
    exact Fin.insertNth_self_removeNth _ _

def Plane.transverse (H : Plane F r) (l : Line F (r+1)) := pairing H.normal l.direction ≠ 0

def Plane.hitParameter (H : Plane F r) (l : Line F (r+1)) :=
  (H.offset-pairing H.normal l.origin)/pairing H.normal l.direction

def Plane.sectionPoint (H : Plane F r) (l : Line F (r+1)) : Fin r → F :=
  H.chart (l.atParam (H.hitParameter l))

theorem Plane.meets_iff (H : Plane F r) (l : Line F (r+1)) (ht : H.transverse l) (t : F) :
    l.atParam t ∈ H.carrier ↔ t=H.hitParameter l := by
  have eq : pairing H.normal (l.atParam t)=pairing H.normal l.origin+t*pairing H.normal l.direction := by
    simp only [pairing,Line.atParam,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    apply congrArg (_ + ·)
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  change pairing H.normal (l.atParam t)=H.offset ↔ t=_
  rw [eq,Plane.hitParameter,eq_div_iff ht]
  constructor <;> intro h <;> linear_combination h

def SpreadSection (L : ι → Line F (r+1)) (H : Plane F r) : Prop :=
  (∀ i,H.transverse (L i)) ∧ Function.Injective (fun i ↦ H.sectionPoint (L i)) ∧
    PointsSpread (fun i ↦ H.sectionPoint (L i))

/-- Definition 3.4. The section is a set of distinct intersection points
and satisfies Definition 3.1 in affine coordinates on the hyperplane. -/
def LinesSpread (L : ι → Line F (r+1)) := ∃ H : Plane F r, SpreadSection L H

def Line.extend {E : Type*} [Field E] (l : Line F d) (φ : F →+* E) : Line E d where
  origin := φ ∘ l.origin
  direction := φ ∘ l.direction
  nonzero h := l.nonzero (by funext j; apply φ.injective; simpa using congrFun h j)

def Plane.extend {E : Type*} [Field E] (H : Plane F r) (φ : F →+* E) : Plane E r where
  normal := φ ∘ H.normal
  offset := φ H.offset
  axis := H.axis
  pivot := (map_ne_zero φ).mpr H.pivot

end
end Spread
