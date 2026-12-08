import KKEntropy.Joints.Multiplicity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic

namespace TightJoints.Curves

open MvPolynomial Module
open scoped BigOperators
noncomputable section

variable {d : ℕ} {K : Type*} [Field K]
abbrev Ambient (d : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin d) K
abbrev Point (d : ℕ) (K : Type*) := Fin d → K

/-- Coordinate functions which have a representative of degree at most n. -/
def filteredRing (I : Ideal (Ambient d K)) (n : ℕ) : Submodule K (Ambient d K ⧸ I) :=
  (restrictTotalDegree (Fin d) K n).map (Ideal.Quotient.mkₐ K I).toLinearMap

instance (I : Ideal (Ambient d K)) (n : ℕ) : FiniteDimensional K (filteredRing I n) := by
  unfold filteredRing
  infer_instance

/-- The Hilbert definition of an irreducible affine curve and its degree:
the coordinate ideal is prime and its affine Hilbert polynomial is linear
with the indicated positive leading coefficient. -/
structure Curve (d : ℕ) (K : Type*) [Field K] where
  ideal : Ideal (Ambient d K)
  prime : ideal.IsPrime
  degree : ℕ
  positive : 0 < degree
  hilbert : ∃ b : ℤ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (finrank K (filteredRing ideal n) : ℤ) = degree * n + b

namespace Curve

variable (C : Curve d K)

attribute [instance] Curve.prime

abbrev Ring := Ambient d K ⧸ C.ideal
abbrev restrict := Ideal.Quotient.mkₐ K C.ideal

def On (p : Point d K) : Prop := ∀ f ∈ C.ideal, eval p f = 0

/-- The Zariski tangent space is cut out by the differentials of all defining equations. -/
def tangent (p : Point d K) : Submodule K (Point d K) where
  carrier := {v | ∀ f ∈ C.ideal, ∑ i, v i * eval p (pderiv i f) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw f hf
    simpa [Pi.add_apply, add_mul, Finset.sum_add_distrib] using
      congrArg₂ (· + ·) (hv f hf) (hw f hf)
  smul_mem' := by
    intro a v hv f hf
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv f hf, mul_zero]

/-- A rational point of a curve is regular when its tangent dimension equals one. -/
def Regular (p : Point d K) : Prop := C.On p ∧ finrank K (C.tangent p) = 1

/-- Definition 2.11 in threshold form, including the identically zero polynomial. -/
def VanishesAlong (m : ℕ) (f : Ambient d K) : Prop :=
  ∀ a : Fin d →₀ ℕ, a.degree < m → Kakeya.hasse a f ∈ C.ideal

theorem mem_filtered {f : Ambient d K} {n : ℕ} (low : f.totalDegree ≤ n) :
    C.restrict f ∈ filteredRing C.ideal n :=
  Submodule.mem_map.mpr ⟨f, (mem_restrictTotalDegree _ _ _).mpr low, rfl⟩

theorem filtered_mono {n m : ℕ} (nm : n ≤ m) :
    filteredRing C.ideal n ≤ filteredRing C.ideal m := by
  rintro _ ⟨f, hf, rfl⟩
  exact C.mem_filtered (((mem_restrictTotalDegree _ _ _).mp hf).trans nm)

theorem filtered_mul {n m : ℕ} {x y : C.Ring}
    (hx : x ∈ filteredRing C.ideal n) (hy : y ∈ filteredRing C.ideal m) :
    x*y ∈ filteredRing C.ideal (n+m) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact (map_mul C.restrict f g) ▸ C.mem_filtered ((totalDegree_mul ..).trans
    (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp hf) ((mem_restrictTotalDegree _ _ _).mp hg)))

end Curve

/-- The regular marked curves at a joint have independent tangent vectors. -/
def IsJoint (C : Set (Curve d K)) (p : Point d K) : Prop :=
  ∃ (curves : Fin d → Curve d K) (v : Fin d → Point d K),
    (∀ i, curves i ∈ C ∧ (curves i).Regular p ∧ v i ∈ (curves i).tangent p) ∧ LinearIndependent K v

end
end TightJoints.Curves
