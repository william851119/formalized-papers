import TightJoints.Curves.AffineTangent
import TightJoints.Curves.Configuration
import TightJoints.Curves.DirectionalJet
import KKEntropy.Joints.LocalJets

namespace TightJoints.Curves.Configuration

open Module MvPolynomial KKEntropy.Joints
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ} (C : TightJoints.Curves.Configuration K P L d)

/-- The tangent frame at a joint, with origin at the joint itself. -/
def frame (p : P) : KKEntropy.Joints.Configuration K Unit (Fin d) d where
  point := fun _ => C.point p
  distinct := fun _ _ _ => Subsingleton.elim ..
  base := fun _ => C.point p
  direction := C.direction p
  pick := fun _ i => i
  incident := fun _ _ => ⟨0, by simp⟩
  independent := fun _ => C.independent p

def chart (p : P) : Chart d K := (C.frame p).chart ()

@[simp] theorem chart_zero (p : P) : C.chart p 0 = C.point p := (C.frame p).chart_zero ()

private theorem add_origin (A : Chart d K) (v : Point d K) : A v = A.linear v + A 0 := by
  have h := A.map_vadd (0 : Point d K) v
  change A (v+0) = A.linear v + A 0 at h
  simpa using h

theorem chart_linear_axis (p : P) (i : Fin d) : (C.chart p).linear (axis i) = C.direction p i := by
  have axis_at := (C.frame p).chart_axis () i 1
  have one : Kakeya.linePoint (0 : Point d K) (axis i) 1 = axis i := by
    funext j; simp [Kakeya.linePoint]
  rw [one, one_smul] at axis_at
  change C.chart p (axis i) = C.point p + C.direction p i at axis_at
  have translation := add_origin (C.chart p) (axis i)
  rw [C.chart_zero, axis_at, add_comm (C.point p)] at translation
  exact add_right_cancel translation.symm

def centered (p : P) (i : Fin d) : Curve d K := (C.curve (C.pick p i)).pullback (C.chart p)

def axisJet (p : P) (i : Fin d) (k : ℕ) :
    (C.centered p i).DirectionalJet 0 (axis i) k :=
  Classical.choice ((C.centered p i).exists_directionalJet 0 (axis i)
    (by exact ((C.curve _).regular_pullback ..).mpr (by rw [C.chart_zero]; exact C.regular p i))
    (by exact ((C.curve _).tangent_pullback ..).mpr (by rw [C.chart_zero, C.chart_linear_axis]; exact C.tangent p i))
    (fun eq => one_ne_zero (α := K) (by simpa [axis] using congrFun eq i)) k)

def coefficient (p : P) (a : Fin d →₀ ℕ) : Ambient d K →ₗ[K] K := (C.frame p).jet () a

theorem vanishes_iff_coefficients (p : P) (r : ℕ) (f : Ambient d K) :
    Kakeya.Vanishes r (C.point p) f ↔ ∀ a : Fin d →₀ ℕ, a.degree < r → C.coefficient p a f = 0 :=
  (C.frame p).vanishes_iff_jets () r f

end
end TightJoints.Curves.Configuration
