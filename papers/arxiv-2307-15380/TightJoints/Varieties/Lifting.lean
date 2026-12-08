import TightJoints.Varieties.Infinitesimal
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Localization.Away.Basic

namespace TightJoints.Varieties
open Curves Module MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

instance (k : ℕ) (K : Type*) [Field K] : (originIdeal k K).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨MvPolynomial.C a,by simp⟩)

abbrev jetProjection (k : ℕ) (K : Type*) [Field K] {r s : ℕ} (h : s≤r) :
    JetRing k K r →ₐ[K] JetRing k K s :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right h)

theorem projection_nilpotent (k : ℕ) (K : Type*) [Field K] {r s : ℕ}
    (h : s≤r) (hs : 0<s) : IsNilpotent (RingHom.ker (jetProjection k K h).toRingHom) := by
  let m := originIdeal k K
  let q := Ideal.Quotient.mk (m^r)
  have le : RingHom.ker (jetProjection k K h).toRingHom ≤ m.map q := by
    intro u hu
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective u
    have hf : f∈m^s := Ideal.Quotient.eq_zero_iff_mem.mp hu
    exact Ideal.mem_map_of_mem q ((Ideal.pow_le_self hs.ne') hf)
  refine ⟨r,eq_bot_iff.mpr ((pow_le_pow_left' le r).trans ?_)⟩
  rw [←Ideal.map_pow]
  exact le_of_eq (Ideal.map_quotient_self (m^r))

namespace Variety
variable (V : Variety K d)

theorem firstAt_isUnit (p : Point d K) (hp : V.On p) (v : Fin k→Point d K)
    (tv : ∀i,v i∈V.tangent p) {h : V.Ring} (good : V.evalAt p hp h ≠ 0) :
    IsUnit (V.firstAt p hp v tv h) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective h
  change IsUnit (Ideal.Quotient.mk _ (MvPolynomial.C (eval p f) +
    linearPart (fun i => differential p (v i) f)))
  apply Ideal.Quotient.isUnit_mk_pow_of_notMem (originIdeal k K)
  change eval (0 : Point k K) _ ≠ 0
  change eval p f ≠ 0 at good
  simpa [linearPart] using good

/-- At a smooth rational point, every list of tangent vectors lifts to
an arbitrary finite jet of the variety, with that prescribed linear part.
The lift is obtained on a smooth principal neighborhood of the point. -/
theorem lift_tangent (p : Point d K) (hp : V.On p) (sm : V.SmoothAt p hp)
    (v : Fin k→Point d K) (tv : ∀i,v i∈V.tangent p) {r : ℕ} (hr : 2≤r) :
    ∃ Φ : V.Ring →ₐ[K] JetRing k K r, (jetProjection k K hr).comp Φ=V.firstAt p hp v tv := by
  obtain ⟨h,hh,hs⟩ := sm
  letI : Algebra.Smooth K (Localization.Away h) := hs
  let f := V.firstAt p hp v tv
  have unit : IsUnit (f h) := V.firstAt_isUnit p hp v tv hh
  have units (y : Submonoid.powers h) : IsUnit (f y) := by
    obtain ⟨n,hn⟩ := y.prop
    rw [←hn,map_pow]; exact unit.pow n
  let F : Localization.Away h →ₐ[K] JetRing k K 2 := IsLocalization.liftAlgHom units
  let Q := jetProjection k K hr
  have sur : Function.Surjective Q := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hr)
  have nil := projection_nilpotent k K hr (by decide)
  let G := Algebra.FormallySmooth.liftOfSurjective F Q sur nil
  refine ⟨G.comp (IsScalarTower.toAlgHom K V.Ring (Localization.Away h)),?_⟩
  apply AlgHom.ext
  intro a
  change Q (G (algebraMap V.Ring (Localization.Away h) a))=f a
  rw [show Q (G _)=_ from Algebra.FormallySmooth.liftOfSurjective_apply F Q sur nil _]
  exact IsLocalization.lift_eq units _

end Variety
end
end TightJoints.Varieties
