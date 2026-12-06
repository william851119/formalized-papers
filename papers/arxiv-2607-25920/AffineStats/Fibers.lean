import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The fibers in the affine lower-bound construction of §2.1. -/

namespace AffineStats

open Module

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- Each nonempty fiber is a translate of the kernel, with the same direction for every lift. -/
theorem preimage_singleton_eq_kernel_flat (π : V →ₗ[ZMod 2] W) {x : V} {t : W} (hx : π x = t) :
    π ⁻¹' {t} = (AffineSubspace.mk' x (LinearMap.ker π) : Set V) := by
  ext y
  change π y = t ↔ π (y - x) = 0
  rw [map_sub, sub_eq_zero, hx]

/-- The pullback construction is the union of the parallel kernel translates indexed by T. -/
theorem preimage_eq_union_kernel_flats (π : V →ₗ[ZMod 2] W) (surj : Function.Surjective π)
    (T : Set W) :
    π ⁻¹' T = ⋃ t : T, (AffineSubspace.mk' (surj t).choose (LinearMap.ker π) : Set V) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · intro hx
    refine ⟨⟨π x, hx⟩, ?_⟩
    rw [← preimage_singleton_eq_kernel_flat π (surj (π x)).choose_spec]
    rfl
  · rintro ⟨t, hx⟩
    rw [← preimage_singleton_eq_kernel_flat π (surj t).choose_spec] at hx
    change π x = t at hx
    exact hx ▸ t.property

/-- A linear projection that is onto on the direction is onto on any translate. -/
theorem surjective_flat_projection (π : V →ₗ[ZMod 2] W)
    (F : AffineSubspace (ZMod 2) V) (hF : (F : Set V).Nonempty)
    (hπ : Function.Surjective (π.domRestrict F.direction)) :
    Function.Surjective (fun x : F ↦ π x) := by
  obtain ⟨x, hx⟩ := hF
  intro t
  obtain ⟨v, hv⟩ := hπ (t - π x)
  change π v = t - π x at hv
  exact ⟨⟨(v : V) + x, AffineSubspace.vadd_mem_of_mem_direction v.property hx⟩,
    by simp [map_add, hv]⟩

/-- Translating each fiber by a chosen origin identifies it with the same direction kernel. -/
noncomputable def flatPreimageEquiv (π : V →ₗ[ZMod 2] W)
    (F : AffineSubspace (ZMod 2) V) (T : Set W)
    (onto : Function.Surjective (fun x : F ↦ π x)) :
    ↥((F : Set V) ∩ π ⁻¹' T) ≃ T × LinearMap.ker (π.domRestrict F.direction) := by
  choose a ha using onto
  change ∀ t, π (a t : V) = t at ha
  exact
    { toFun := fun x ↦
        (⟨π x, x.property.2⟩,
          ⟨⟨x.val - (a (π x) : V), AffineSubspace.vsub_mem_direction x.property.1 (a _).property⟩,
            by change π (x.val - (a (π x) : V)) = 0; rw [map_sub, ha, sub_self]⟩)
      invFun := fun ⟨t, v⟩ ↦ ⟨(v.val : V) + (a t : V), by
        refine ⟨AffineSubspace.vadd_mem_of_mem_direction v.val.property (a _).property, ?_⟩
        have hv : π (v.val : V) = 0 := v.property
        change π ((v.val : V) + (a t : V)) ∈ T
        simpa only [map_add, hv, zero_add, ha] using t.property⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel _ _)
      right_inv := fun ⟨t, v⟩ ↦ by
        have hv : π (v.val : V) = 0 := v.property
        have ht : π ((v.val : V) + (a t : V)) = t := by rw [map_add, hv, zero_add, ha]
        apply Prod.ext
        · exact Subtype.ext ht
        · apply Subtype.ext
          apply Subtype.ext
          change (v.val : V) + (a t : V) - (a (π ((v.val : V) + (a t : V))) : V) = _
          rw [ht, add_sub_cancel_right] }

variable [FiniteDimensional (ZMod 2) V]

/-- The restriction kernel has dimension k when its domain and image have dimensions d and d-k. -/
theorem finrank_restriction_kernel (π : V →ₗ[ZMod 2] W) (U : Submodule (ZMod 2) V)
    {d k : ℕ} (hkd : k ≤ d) (hU : finrank (ZMod 2) U = d) (hW : finrank (ZMod 2) W = d - k)
    (hπ : Function.Surjective (π.domRestrict U)) :
    finrank (ZMod 2) (LinearMap.ker (π.domRestrict U)) = k := by
  have h := (π.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top, hW, hU] at h
  omega

/-- The cardinality of the intersection with the full preimage of any target set. -/
theorem flat_inter_preimage_ncard (π : V →ₗ[ZMod 2] W)
    (F : AffineSubspace (ZMod 2) V) (T : Set W) (hF : (F : Set V).Nonempty)
    {d k : ℕ} (hkd : k ≤ d) (hU : finrank (ZMod 2) F.direction = d)
    (hW : finrank (ZMod 2) W = d - k) (hπ : Function.Surjective (π.domRestrict F.direction)) :
    ((F : Set V) ∩ π ⁻¹' T).ncard = T.ncard * 2 ^ k := by
  change Nat.card _ = Nat.card T * 2 ^ k
  rw [Nat.card_congr (flatPreimageEquiv π F T (surjective_flat_projection π F hF hπ)), Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ↥(π.domRestrict F.direction).ker), Nat.card_zmod,
    finrank_restriction_kernel π F.direction hkd hU hW hπ]

/-- Every fiber in the flat consists of exactly 2^k points. -/
theorem flat_fiber_ncard (π : V →ₗ[ZMod 2] W)
    (F : AffineSubspace (ZMod 2) V) (t : W) (hF : (F : Set V).Nonempty)
    {d k : ℕ} (hkd : k ≤ d) (hU : finrank (ZMod 2) F.direction = d)
    (hW : finrank (ZMod 2) W = d - k) (hπ : Function.Surjective (π.domRestrict F.direction)) :
    ((F : Set V) ∩ π ⁻¹' {t}).ncard = 2 ^ k := by
  simpa using flat_inter_preimage_ncard π F {t} hF hkd hU hW hπ

end AffineStats
