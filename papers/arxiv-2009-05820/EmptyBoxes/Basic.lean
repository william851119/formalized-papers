import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace EmptyBoxes
open Finset

abbrev Point (d : ℕ) := Fin d → ℝ

def inCube {d : ℕ} (x : Point d) : Prop := ∀ i, 0≤x i ∧ x i≤1

/-- Endpoints of an axis-parallel open box. -/
structure Box (d : ℕ) where
  lo : Point d
  hi : Point d

namespace Box
variable {d : ℕ}

def InUnit (b : Box d) : Prop := ∀ i, 0≤b.lo i ∧ b.lo i<b.hi i ∧ b.hi i≤1

def Contains (b : Box d) (x : Point d) : Prop := ∀ i, b.lo i<x i ∧ x i<b.hi i

noncomputable def vol (b : Box d) : ℝ := ∏ i, (b.hi i-b.lo i)

def EmptyOf (b : Box d) (P : Finset (Point d)) : Prop := ∀ x∈P, ¬b.Contains x

theorem volume_pos (b : Box d) (h : b.InUnit) : 0<b.vol :=
  Finset.prod_pos (fun i _ => sub_pos.mpr (h i).2.1)

theorem volume_le_one (b : Box d) (h : b.InUnit) : b.vol≤1 := by
  apply Finset.prod_le_one
  · intro i _
    exact sub_nonneg.mpr (h i).2.1.le
  · intro i _
    linarith [(h i).1,(h i).2.2]

end Box

/-- Dispersion of a finite point set in the closed unit cube. -/
noncomputable def dispersion {d : ℕ} (P : Finset (Point d)) : ℝ :=
  sSup {v : ℝ | ∃ b : Box d, b.InUnit ∧ b.EmptyOf P ∧ b.vol=v}

/-- Optimal dispersion of exactly n points. -/
noncomputable def minDispersion (d n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ P : Finset (Point d), P.card=n ∧ (∀ x∈P, inCube x) ∧ dispersion P=v}

theorem volume_le_dispersion {d : ℕ} {b : Box d} (unit : b.InUnit)
    {P : Finset (Point d)} (empty : b.EmptyOf P) : b.vol≤dispersion P := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro v ⟨b,h,_,rfl⟩
    exact b.volume_le_one h
  · exact ⟨b,unit,empty,rfl⟩

end EmptyBoxes
