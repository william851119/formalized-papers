import AffineStats.Grassmann
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A flat has one direction and one coset of that direction, §2. -/

namespace AffineStats

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- The flat associated with a quotient point, independently of its representative. -/
noncomputable def cosetFlat {d : ℕ} (U : Plane V d) (q : V ⧸ U.val) : Flat V d :=
  ⟨AffineSubspace.mk' q.out U.val, AffineSubspace.mk'_nonempty _ _,
    (congrArg (fun S : Submodule (ZMod 2) V => Module.finrank (ZMod 2) S)
      (AffineSubspace.direction_mk' _ _)).trans U.property⟩

theorem mem_cosetFlat {d : ℕ} (U : Plane V d) (q : V ⧸ U.val) (x : V) :
    x ∈ (cosetFlat U q).val ↔ (Submodule.Quotient.mk x : V ⧸ U.val) = q := by
  change x - q.out ∈ U.val ↔ _
  rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_out]

/-- A uniform d-flat is equivalently specified by its d-dimensional direction
and a coset in the quotient by that direction. -/
noncomputable def flatCosetEquiv (d : ℕ) : ((U : Plane V d) × (V ⧸ U.val)) ≃ Flat V d := by
  apply Equiv.ofBijective (fun p => cosetFlat p.1 p.2)
  constructor
  · rintro ⟨U,u⟩ ⟨W,w⟩ h
    have eqDir := congrArg (fun F : Flat V d => F.val.direction) h
    have huw : U = W := Subtype.ext (by simpa [cosetFlat] using eqDir)
    subst W
    change cosetFlat U u = cosetFlat U w at h
    have hu : u.out ∈ (cosetFlat U u).val := (mem_cosetFlat ..).mpr (Submodule.Quotient.mk_out u)
    have hw : u.out ∈ (cosetFlat U w).val := by rwa [← h]
    have eq := (mem_cosetFlat ..).mp hw
    rw [Submodule.Quotient.mk_out] at eq
    cases eq
    rfl
  · intro F
    obtain ⟨x,hx⟩ := F.property.1
    let U : Plane V d := ⟨F.val.direction, F.property.2⟩
    let q : V ⧸ U.val := Submodule.Quotient.mk x
    refine ⟨⟨U,q⟩, Subtype.ext ?_⟩
    apply AffineSubspace.ext_of_direction_eq (AffineSubspace.direction_mk' _ _)
    exact ⟨x, (mem_cosetFlat U q x).mpr rfl, hx⟩

theorem card_cosets [Finite V] {d : ℕ} (U : Plane V d) :
    Nat.card (V ⧸ U.val) = 2 ^ (Module.finrank (ZMod 2) V - d) := by
  have h := Submodule.finrank_quotient_add_finrank U.val
  rw [U.property] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
  simp [Nat.card_eq_fintype_card, ZMod.card, show Module.finrank (ZMod 2) (V ⧸ U.val) =
    Module.finrank (ZMod 2) V - d by omega]

theorem card_flats [Finite V] (d : ℕ) :
    Nat.card (Flat V d) = 2^(Module.finrank (ZMod 2) V - d) * Nat.card (Plane V d) := by
  classical
  letI := Fintype.ofFinite (Plane V d)
  letI : ∀ U : Plane V d, Finite (V ⧸ U.val) := fun U =>
    Finite.of_surjective U.val.mkQ U.val.mkQ_surjective
  rw [← Nat.card_congr (flatCosetEquiv (V := V) d), Nat.card_sigma]
  simp [card_cosets, Nat.card_eq_fintype_card, Nat.mul_comm]

end AffineStats
