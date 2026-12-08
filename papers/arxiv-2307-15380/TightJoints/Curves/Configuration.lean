import TightJoints.Curves.Basic
import Mathlib.Data.Real.Basic

namespace TightJoints.Curves

/-- The d chosen regular curve incidences at each joint, as fixed in §2.1. -/
structure Configuration (K P L : Type*) [Field K] (d : ℕ) where
  point : P → Point d K
  distinct : Function.Injective point
  curve : L → Curve d K
  pick : P → Fin d → L
  direction : P → Fin d → Point d K
  regular : ∀ p i, (curve (pick p i)).Regular (point p)
  tangent : ∀ p i, direction p i ∈ (curve (pick p i)).tangent (point p)
  independent : ∀ p, LinearIndependent K (direction p)

namespace Configuration

open Finset Module
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} (C : Configuration K P L d)

theorem pick_injective (p : P) : Function.Injective (C.pick p) := by
  intro i j same
  by_contra ne
  let T := (C.curve (C.pick p i)).tangent (C.point p)
  have vi : C.direction p i ∈ T := C.tangent p i
  have vj : C.direction p j ∈ T := by
    change C.direction p j ∈ (C.curve (C.pick p i)).tangent _
    rw [same]
    exact C.tangent p j
  obtain ⟨c, rel⟩ := exists_smul_eq_of_finrank_eq_one (C.regular p i).2
    (x := (⟨C.direction p i, vi⟩ : T)) (fun eq => (C.independent p).ne_zero i (congrArg Subtype.val eq))
    ⟨C.direction p j, vj⟩
  let b := basisOfPiSpaceOfLinearIndependent (C.independent p)
  have vec (k) : b k = C.direction p k := congrFun (coe_basisOfPiSpaceOfLinearIndependent (C.independent p)) k
  have eq : c • C.direction p i = C.direction p j := congrArg Subtype.val rel
  rw [← vec i, ← vec j] at eq
  have one := congrArg (fun x => b.repr x j) eq
  simp [ne] at one

def curvePoints [Fintype P] (l : L) : Finset P := univ.filter fun p => ∃ i, C.pick p i = l

@[simp] theorem mem_curvePoints [Fintype P] (l : L) (p : P) :
    p ∈ C.curvePoints l ↔ ∃ i, C.pick p i = l := by simp [curvePoints]

def cost [Fintype P] (l : L) : ℕ := min (C.curve l).degree (C.curvePoints l).card

/-- Section 5's beta parameter. Capping a degree by the number of marked
incidences gives beta=1 whenever the curve imposes no restriction. -/
def beta [Fintype P] (z : P → ℝ) (p : P) (i : Fin d) : ℝ :=
  let l := C.pick p i
  1 - (((C.curvePoints l).card - C.cost l : ℕ) : ℝ) * z p / ∑ q ∈ C.curvePoints l, z q

end
end Configuration
end TightJoints.Curves
