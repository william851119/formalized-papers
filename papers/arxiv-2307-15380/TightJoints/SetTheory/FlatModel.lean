import TightJoints.SetTheory.Systems
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

namespace TightJoints.SetTheory
open Finset Module
variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- A marked realization of a joint set system by affine flats. Flat labels
retain multiplicity. The direct-sum tangent condition is recorded by an
ambient basis, with one block for each chosen flat. -/
structure FlatModel (K : Type*) [Field K] (k m : Fin r→ℕ) (A : Finset (Finset V))
    (F : Fin r→Finset (Finset V)) where
  point : ↥A → Fin (dimension k m) → K
  distinct : Function.Injective point
  flat : (i : Fin r) → ↥(F i) → AffineSubspace K (Fin (dimension k m) → K)
  flat_nonempty : ∀ i E, (flat i E : Set (Fin (dimension k m) → K)).Nonempty
  flat_dim : ∀ i E, finrank K (flat i E).direction=k i
  flat_injective : ∀ i,k i<dimension k m → Function.Injective (flat i)
  pick : ↥A → (a : Slot m) → ↥(F a.1)
  pick_injective : ∀ P,Function.Injective (fun a => (⟨a.1,pick P a⟩ : Σ i, ↥(F i)))
  incident : ∀ P a,point P∈flat a.1 (pick P a)
  basis : (P : ↥A) → Basis ((a : Slot m) × Fin (k a.1)) K (Fin (dimension k m)→K)
  basis_mem : ∀ P a j,basis P ⟨a,j⟩∈(flat a.1 (pick P a)).direction

end TightJoints.SetTheory
