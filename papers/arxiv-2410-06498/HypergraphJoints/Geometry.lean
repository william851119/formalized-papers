import HypergraphJoints.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

open Finset Function
open scoped Classical

namespace HypergraphJoints

abbrev Space (K : Type*) (d : ℕ) := Fin d → K

variable {d r : ℕ} {K : Type*} [Field K]

/-- The span of the coordinate vectors complementary to an edge. -/
def coordinateSpace (K : Type*) [Field K] (e : Finset (Fin d)) : Submodule K (Space K d) where
  carrier := {x | ∀ j ∈ e, x j = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j hj; simp [hx j hj, hy j hj]
  smul_mem' := by intro a x hx j hj; simp [hx j hj]

abbrev coordinateFlat (K : Type*) [Field K] (e : Finset (Fin d)) :=
  (coordinateSpace K e).toAffineSubspace

theorem coordinateFlat_injective : Injective (coordinateFlat K (d := d)) := by
  intro e f h
  have sub (a b : Finset (Fin d)) (eq : coordinateFlat K a = coordinateFlat K b) : a ⊆ b := by
    intro j hj
    by_contra hmiss
    let x : Space K d := fun t => if t = j then 1 else 0
    have belongs : x ∈ coordinateFlat K b := by
      intro i hi
      change (if i = j then (1 : K) else 0) = 0
      exact if_neg (fun hij : i = j => hmiss (hij ▸ hi))
    rw [← eq] at belongs
    have zero : x j = 0 := belongs j hj
    simp [x] at zero
  exact Subset.antisymm (sub e f h) (sub f e h.symm)

namespace Pattern

variable (H : Pattern d r) (L : Fin r → Type*)

abbrev Tuple := (e : H.Edge) → L e.1
abbrev Flats (K : Type*) [Field K] (d : ℕ) (L : Fin r → Type*) :=
  (i : Fin r) → L i → AffineSubspace K (Space K d)

/-- Different indices in `L i` allow repeated copies of an affine flat. Definition 1.8
requires a single affine coordinate system for all entries of a witnessing tuple. -/
def Forms (F : Flats K d L) (p : Space K d) (T : H.Tuple L) : Prop :=
  ∃ A : Space K d ≃ᵃ[K] Space K d, A 0 = p ∧
    ∀ e, F e.1 (T e) = (coordinateFlat K (H.vertices e)).map A.toAffineMap

def IsJoint (F : Flats K d L) (p : Space K d) : Prop := ∃ T, H.Forms L F p T

theorem Forms.contains {F : Flats K d L} {p : Space K d} {T : H.Tuple L}
    (forms : H.Forms L F p T) (e : H.Edge) : p ∈ F e.1 (T e) := by
  obtain ⟨A, ha, h⟩ := forms
  rw [h e, ← ha]
  exact ⟨0, (coordinateSpace K (H.vertices e)).zero_mem, rfl⟩

/-- A deterministic witnessing tuple preserves the edge entropy within each color. -/
theorem Forms.color_injective {F : Flats K d L} {p : Space K d} {T : H.Tuple L}
    (forms : H.Forms L F p T) (i : Fin r) :
    @Injective (H.Class i) (L i) (fun e => T (Sigma.mk i e)) := by
  obtain ⟨A, _, h⟩ := forms
  intro e f eq
  have hflat := congrArg (F i) eq
  rw [h ⟨i,e⟩, h ⟨i,f⟩] at hflat
  have pulled := congrArg (AffineSubspace.comap A.toAffineMap) hflat
  simp only [AffineSubspace.comap_map_eq_of_injective (f := A.toAffineMap) A.injective] at pulled
  exact Subtype.ext (coordinateFlat_injective pulled)

/-- A finite family of distinct marked joints. Applying this to the family of all
joints gives the paper's configuration. The flat indices may carry multiplicity. -/
structure Configuration (K : Type*) [Field K] (H : Pattern d r) (P : Type*) (L : Fin r → Type*) where
  point : P → Space K d
  point_injective : Injective point
  flat : Flats K d L
  flat_nonempty : ∀ i l, (flat i l : Set (Space K d)).Nonempty
  flat_dimension : ∀ i l, Module.finrank K (flat i l).direction = H.dim i
  joint : ∀ p, H.IsJoint L flat (point p)

end Pattern
end HypergraphJoints
