import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card

/-! The finite and limiting affine-flat statistics in §1 of arXiv:2607.25920v1. -/

namespace AffineStats

abbrev Space (n : ℕ) := Fin n → ZMod 2

variable (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]

/-- The linear Grassmannian over the two-element field. -/
abbrev Plane (d : ℕ) := {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = d}

/-- Nonempty affine subspaces are counted once each, independently of their base points. -/
abbrev Flat (d : ℕ) := {F : AffineSubspace (ZMod 2) V //
  (F : Set V).Nonempty ∧ Module.finrank (ZMod 2) F.direction = d}

instance [Finite V] (d : ℕ) : Finite (Flat V d) :=
  Finite.of_injective (fun F : Flat V d => (F.1 : Set V))
    (SetLike.coe_injective.comp Subtype.val_injective)

instance [Finite V] (d : ℕ) : Finite (Plane V d) :=
  Finite.of_injective (fun U : Plane V d => (U.1 : Set V))
    (SetLike.coe_injective.comp Subtype.val_injective)

variable {V}

/-- The fraction of all d-flats that meet A in s points. -/
noncomputable def flatDensity (d s : ℕ) (A : Set V) : ℝ :=
  (Nat.card {F : Flat V d // ((F.val : Set V) ∩ A).ncard = s} : ℝ) / Nat.card (Flat V d)

/-- The maximum over every subset of the ambient space, as in §1. -/
noncomputable def lambdaFinite (n d s : ℕ) : ℝ := by
  classical
  let sets : Finset (Set (Space n)) := Finset.univ
  exact sets.sup' Finset.univ_nonempty (flatDensity d s)

/-- The limit as the ambient dimension goes to infinity with d and s fixed. -/
noncomputable def lambda (d s : ℕ) : ℝ :=
  limUnder Filter.atTop (fun n => lambdaFinite n d s)

theorem flatDensity_le_lambdaFinite (n d s : ℕ) (A : Set (Space n)) :
    flatDensity d s A ≤ lambdaFinite n d s := by
  classical
  exact Finset.le_sup' (f := flatDensity d s) (Finset.mem_univ A)

theorem lambdaFinite_attained (n d s : ℕ) :
    ∃ A : Set (Space n), flatDensity d s A = lambdaFinite n d s := by
  classical
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Set (Space n))).Nonempty)
    (flatDensity d s)
  exact ⟨A, hA.symm⟩

end AffineStats
