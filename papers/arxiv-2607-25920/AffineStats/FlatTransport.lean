import AffineStats.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! Coordinate charts and the affine symmetry used in the averaging argument of §1. -/

open Module
namespace AffineStats

/-- Choose an origin and linear coordinates on a nonempty flat. -/
noncomputable def flatChart {m d : ℕ} (F : Flat (Space m) d) [Nonempty F.val] :
    Space d ≃ᵃ[ZMod 2] F.val := by
  let a : F.val := Classical.choice inferInstance
  let lin : Space d ≃ₗ[ZMod 2] F.val.direction :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Space] using F.property.2.symm)
  exact lin.toAffineEquiv.trans (AffineEquiv.vaddConst (ZMod 2) a)

private theorem map_direction {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U W : Submodule (ZMod 2) V)
    (h : finrank (ZMod 2) U = finrank (ZMod 2) W) :
    ∃ e : V ≃ₗ[ZMod 2] V, U.map e.toLinearMap = W := by
  obtain ⟨U',hU⟩ := U.exists_isCompl
  obtain ⟨W',hW⟩ := W.exists_isCompl
  let a : U ≃ₗ[ZMod 2] W := LinearEquiv.ofFinrankEq _ _ h
  let b : U' ≃ₗ[ZMod 2] W' := LinearEquiv.ofFinrankEq _ _ (by
    have hu := Submodule.finrank_add_eq_of_isCompl hU
    have hw := Submodule.finrank_add_eq_of_isCompl hW
    omega)
  let e := ((U.prodEquivOfIsCompl U' hU).symm.trans (a.prodCongr b)).trans (W.prodEquivOfIsCompl W' hW)
  have he (u : U) : e u = (a u : V) := by
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨e, le_antisymm ?_ ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    change e u ∈ W
    rw [show e u = _ from he ⟨u,hu⟩]
    exact (a ⟨u,hu⟩).property
  · intro w hw
    let u := a.symm ⟨w,hw⟩
    refine ⟨u.val,u.property,?_⟩
    change e u.val = w
    simpa [u] using he u

/-- Any two affine d-flats of the same ambient space are conjugate by an affine automorphism. -/
theorem flat_transitive {m d : ℕ} (F G : Flat (Space m) d) :
    ∃ e : Space m ≃ᵃ[ZMod 2] Space m, F.val.map e.toAffineMap = G.val := by
  obtain ⟨a,ha⟩ := F.property.1
  obtain ⟨b,hb⟩ := G.property.1
  obtain ⟨e,he⟩ := map_direction F.val.direction G.val.direction (F.property.2.trans G.property.2.symm)
  let iso := AffineEquiv.ofLinearEquiv e a b
  refine ⟨iso, ?_⟩
  calc
    F.val.map iso.toAffineMap = (AffineSubspace.mk' a F.val.direction).map iso.toAffineMap :=
      congrArg (fun S : AffineSubspace (ZMod 2) (Space m) => S.map iso.toAffineMap) (AffineSubspace.mk'_eq ha).symm
    _ = AffineSubspace.mk' b G.val.direction := by
      rw [AffineSubspace.map_mk']
      change AffineSubspace.mk' (iso a) (F.val.direction.map e.toLinearMap) = _
      simp [iso, AffineEquiv.ofLinearEquiv_apply, he]
    _ = G.val := AffineSubspace.mk'_eq hb

end AffineStats
