import ConvexHoles.TowerFibers
import Mathlib.RingTheory.Valuation.LocalSubring

namespace ConvexHoles.Tower
noncomputable section

variable {K L : Type*} [Field K] [Field L]

theorem nonunit_comap (W : ValuationSubring L) (f : K →+* L) (a : K) :
    a ∈ (W.comap f).nonunits ↔ f a ∈ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or,ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap,map_inv₀,map_eq_zero]

/-- A valuation restricts to the specified base place precisely when
its center on the base valuation ring is the maximal ideal. -/
theorem restriction_of_center (R : ValuationSubring K) (W : ValuationSubring L)
    (f : K →+* L) (contains : ∀ a : R, f a ∈ W)
    (center : ∀ a : R, f a ∈ W.nonunits ↔ a ∈ IsLocalRing.maximalIdeal R) :
    W.comap f = R := by
  apply le_antisymm _ (fun x hx => contains ⟨x,hx⟩)
  intro x hx
  by_contra bad
  have hi := (R.mem_or_inv_mem x).resolve_left bad
  have n := (center ⟨x⁻¹,hi⟩).mpr
    (R.coe_mem_nonunits_iff.mp (R.inv_mem_nonunits_iff.mpr (.inr bad)))
  exact ((W.comap f).inv_mem_nonunits_iff.mp ((nonunit_comap W f _).mpr n)).elim
    (fun e => bad (e ▸ R.zero_mem)) (fun h => h hx)

variable [Algebra K L]

def restrictToRing (R : ValuationSubring K) (W : ValuationSubring L)
    (overPlace : W.comap (algebraMap K L)=R) : R →+* W :=
  ((algebraMap K L).comp R.toSubring.subtype).codRestrict W.toSubring
    (fun a => show (a:K) ∈ W.comap (algebraMap K L) from overPlace ▸ a.2)

/-- Every place above R contains the integral closure of R in the extension. -/
theorem integralClosure_in_place (R : ValuationSubring K) (W : ValuationSubring L)
    (overPlace : W.comap (algebraMap K L)=R) : (integralClosure R L).toSubring ≤ W.toSubring := by
  letI : Algebra R W := (restrictToRing R W overPlace).toAlgebra
  letI : IsScalarTower R W L := .of_algebraMap_eq (fun _ => rfl)
  intro x hx
  have h : IsIntegral R x := hx
  obtain ⟨a,e⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=W) (K:=L)).mp h.tower_top
  exact e ▸ a.2

def extensionCenter (R : ValuationSubring K) (W : ValuationSubring L)
    (overPlace : W.comap (algebraMap K L)=R) : Ideal (integralClosure R L) :=
  (IsLocalRing.maximalIdeal W).comap (Subring.inclusion (integralClosure_in_place R W overPlace))

theorem center_mem (R : ValuationSubring K) (W : ValuationSubring L)
    (overPlace : W.comap (algebraMap K L)=R) (a : integralClosure R L) :
    a ∈ extensionCenter R W overPlace ↔ (a:L) ∈ W.nonunits :=
  W.coe_mem_nonunits_iff.symm

theorem extensionCenter_prime (R : ValuationSubring K) (W : ValuationSubring L)
    (overPlace : W.comap (algebraMap K L)=R) : (extensionCenter R W overPlace).IsPrime :=
  Ideal.comap_isPrime _ _

theorem extensionCenter_liesOver (R : ValuationSubring K) (W : ValuationSubring L)
    (overPlace : W.comap (algebraMap K L)=R) :
    (extensionCenter R W overPlace).LiesOver (IsLocalRing.maximalIdeal R) := by
  constructor
  ext a
  change _ ↔ algebraMap R (integralClosure R L) a ∈ extensionCenter R W overPlace
  rw [center_mem,←R.coe_mem_nonunits_iff]
  change _ ↔ algebraMap K L (a:K) ∈ W.nonunits
  rw [←nonunit_comap,overPlace]

end
end ConvexHoles.Tower
