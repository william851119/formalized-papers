import ConvexHoles.AllPlaceSum
import Mathlib.FieldTheory.Finiteness

namespace ConvexHoles.Tower
open Ideal IsLocalRing
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (R : ValuationSubring K) [IsDiscreteValuationRing R]
  [IsFractionRing (integralClosure R L) L] [IsDedekindDomain (integralClosure R L)]

private def residueCongr {V W : ValuationSubring L} (e : V=W) :
    ResidueField V ≃+* ResidueField W := by subst W; exact RingEquiv.refl _

def extensionResidueEquiv (W : PlacesOver (L:=L) R) :
    (integralClosure R L) ⧸ (extensionCenter R W.1 W.2) ≃+* ResidueField W.1 := by
  let S := integralClosure R L
  let Q := extensionCenter R W.1 W.2
  letI : IsFractionRing S.toSubring L := ‹IsFractionRing (integralClosure R L) L›
  letI : IsDedekindDomain S.toSubring := ‹IsDedekindDomain (integralClosure R L)›
  letI : Q.IsPrime := extensionCenter_prime R W.1 W.2
  letI : Q.LiesOver (maximalIdeal R) := extensionCenter_liesOver R W.1 W.2
  have nz : Q ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) _
  letI : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime nz inferInstance
  have e := eq_primePlace_of_center S.toSubring Q nz W.1 (integralClosure_in_place R W.1 W.2)
    (fun a => (center_mem R W.1 W.2 a).symm)
  exact (primeResidueEquiv S.toSubring Q nz).trans (residueCongr e.symm)

theorem extension_dvr (W : PlacesOver (L:=L) R) : IsDiscreteValuationRing W.1 := by
  let S := integralClosure R L
  let Q := extensionCenter R W.1 W.2
  letI : IsFractionRing S.toSubring L := ‹IsFractionRing (integralClosure R L) L›
  letI : IsDedekindDomain S.toSubring := ‹IsDedekindDomain (integralClosure R L)›
  letI : Q.IsPrime := extensionCenter_prime R W.1 W.2
  letI : Q.LiesOver (maximalIdeal R) := extensionCenter_liesOver R W.1 W.2
  have nz : Q ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) _
  have e := eq_primePlace_of_center S.toSubring Q nz W.1 (integralClosure_in_place R W.1 W.2)
    (fun a => (center_mem R W.1 W.2 a).symm)
  rw [e]
  exact primePlace_dvr _ _ _

/-- The relative inertia degree measured on the integral model gives
the actual residue-field cardinality at every child of a base place. -/
theorem extension_residue_card [Module.Finite R (integralClosure R L)] (W : PlacesOver (L:=L) R) :
    Nat.card (ResidueField W.1) = Nat.card (ResidueField R) ^ inertiaAt R W := by
  let S := integralClosure R L
  let Q := extensionCenter R W.1 W.2
  let p := maximalIdeal R
  letI : Q.IsPrime := extensionCenter_prime R W.1 W.2
  letI : Q.LiesOver p := extensionCenter_liesOver R W.1 W.2
  letI : Field (R ⧸ p) := Ideal.Quotient.field p
  calc
    _ = Nat.card (S ⧸ Q) := Nat.card_congr (extensionResidueEquiv R W).symm.toEquiv
    _ = Nat.card (R ⧸ p) ^ Module.finrank (R ⧸ p) (S ⧸ Q) := Module.natCard_eq_pow_finrank
    _ = _ := congrArg (_ ^ ·) (inertiaDeg_algebraMap p Q).symm

theorem ramification_inertia_pos [Module.Finite R (integralClosure R L)] (W : PlacesOver (L:=L) R) :
    0 < ramificationAt R W ∧ 0 < inertiaAt R W := by
  let Q := extensionCenter R W.1 W.2
  letI : Q.IsPrime := extensionCenter_prime R W.1 W.2
  letI : Q.LiesOver (maximalIdeal R) := extensionCenter_liesOver R W.1 W.2
  exact ⟨Nat.pos_of_ne_zero (IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver Q
    (IsDiscreteValuationRing.not_a_field R)),inertiaDeg_pos (maximalIdeal R) Q⟩

private theorem log_card_pow (k : Type*) [Field k] [CharP k 2] (n : ℕ) :
    Nat.log 2 ((Nat.card k)^n) = Nat.log 2 (Nat.card k)*n := by
  cases finite_or_infinite k with
  | inl fin =>
    letI : Finite k := fin
    letI : Algebra (ZMod 2) k := ZMod.algebra _ 2
    have c : Nat.card k = 2 ^ Module.finrank (ZMod 2) k := by
      simpa using Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=k)
    rw [c,←pow_mul,Nat.log_pow (by decide),Nat.log_pow (by decide)]
  | inr inf =>
    letI : Infinite k := inf
    cases n <;> simp

/-- The absolute binary residue degree is multiplied by the inertia
degree in an extension. For a finite residue field, this is its dimension
over F₂. -/
theorem extension_degree [CharP K 2] [Module.Finite R (integralClosure R L)]
    (W : PlacesOver (L:=L) R) :
    Nat.log 2 (Nat.card (ResidueField W.1)) =
      Nat.log 2 (Nat.card (ResidueField R))*inertiaAt R W := by
  letI : CharP R 2 := R.toSubring.subtype.charP Subtype.val_injective 2
  letI : CharP (ResidueField R) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [map_natCast,map_zero] using
      congrArg (IsLocalRing.residue R) (CharP.cast_eq_zero R 2))
  rw [extension_residue_card]
  exact log_card_pow _ _

end
end ConvexHoles.Tower
