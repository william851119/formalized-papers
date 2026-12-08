import TightJoints.Curves.Configuration

namespace TightJoints.Curves
open Finset
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

/-- Choosing the d independent tangents from the definition of a joint
produces the marked configuration used throughout the proof. -/
def mark (J : Finset (Point d K)) (B : Finset (Curve d K))
    (joints : ∀ p ∈ J, IsJoint (B : Set (Curve d K)) p) : Configuration K ↥J ↥B d := by
  classical
  let curves (p : ↥J) := (joints p.val p.property).choose
  have h (p : ↥J) := (joints p.val p.property).choose_spec
  let v (p : ↥J) := (h p).choose
  have k (p : ↥J) := (h p).choose_spec
  exact {
    point := Subtype.val
    distinct := Subtype.val_injective
    curve := Subtype.val
    pick := fun p i => ⟨curves p i, ((k p).1 i).1⟩
    direction := v
    regular := fun p i => ((k p).1 i).2.1
    tangent := fun p i => ((k p).1 i).2.2
    independent := fun p => (k p).2 }

end
end TightJoints.Curves
