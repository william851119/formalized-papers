import ConvexHoles.TowerFibers
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DedekindDomain.Dvr

namespace ConvexHoles.Tower
noncomputable section

variable {K : Type*} [Field K] (A : Subring K) [IsFractionRing A K]
  [IsDedekindDomain A] (P : Ideal A) [P.IsPrime]

/-- The local ring at a nonzero prime of the integral model, embedded
in its actual fraction field. -/
def primePlace (hP : P ≠ ⊥) : ValuationSubring K := by
  let B := (LocalSubring.ofPrime A P).toSubring
  letI : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP B
  letI : IsFractionRing B K := IsFractionRing.of_field (R:=B) (K:=K) (fun x => by
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (A:=A) x
    exact ⟨algebraMap A B a,algebraMap A B b,e.symm⟩)
  refine ValuationSubring.ofSubring B (fun x => ?_)
  exact (ValuationRing.isInteger_or_isInteger B x).imp
    (fun ⟨a,e⟩ => e ▸ a.2) (fun ⟨a,e⟩ => e ▸ a.2)

theorem primePlace_contains (hP : P ≠ ⊥) : A ≤ (primePlace A P hP).toSubring :=
  LocalSubring.le_ofPrime A P

theorem primePlace_dvr (hP : P ≠ ⊥) : IsDiscreteValuationRing (primePlace A P hP) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP (LocalSubring.ofPrime A P).toSubring

def primeResidueEquiv (hP : P ≠ ⊥) [P.IsMaximal] :
    A ⧸ P ≃+* IsLocalRing.ResidueField (primePlace A P hP) :=
  IsLocalization.AtPrime.equivQuotMaximalIdeal P (LocalSubring.ofPrime A P).toSubring

theorem primePlace_center (hP : P ≠ ⊥) (a : A) :
    (a:K) ∈ (primePlace A P hP).nonunits ↔ a ∈ P := by
  let B := (LocalSubring.ofPrime A P).toSubring
  let V := primePlace A P hP
  have e := V.coe_mem_nonunits_iff (a:=⟨a,primePlace_contains A P hP a.2⟩)
  rw [IsLocalRing.mem_maximalIdeal] at e
  change _ ↔ ¬ IsUnit (algebraMap A B a) at e
  simpa [IsLocalization.AtPrime.isUnit_to_map_iff B P a] using e

/-- The center on the unlocalized ring determines an extension
valuation uniquely. Denominators outside the center have value one. -/
theorem eq_primePlace_of_center (hP : P ≠ ⊥) (W : ValuationSubring K)
    (contains : A ≤ W.toSubring) (center : ∀ a : A, (a:K) ∈ W.nonunits ↔ a ∈ P) :
    W = primePlace A P hP := by
  let B := (LocalSubring.ofPrime A P).toSubring
  let V := primePlace A P hP
  have compare (x : B) : ∃ a : A, W.valuation (x:K) = W.valuation (a:K) ∧
      V.valuation (x:K) = V.valuation (a:K) := by
    obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj P.primeCompl x
    have denom (U : ValuationSubring K) (c : A ≤ U.toSubring)
        (h : ∀ a : A, (a:K) ∈ U.nonunits ↔ a ∈ P) : U.valuation (s.1:K)=1 := by
      apply le_antisymm (U.valuation_le_one ⟨s.1,c s.1.2⟩)
      exact le_of_not_gt (fun lt => s.2 ((h s.1).mp (U.mem_nonunits_iff.mpr lt)))
    have eqn : (x:K)*(s.1:K)=(a:K) := congrArg Subtype.val e
    refine ⟨a,?_,?_⟩
    · simpa [map_mul,denom W contains center] using congrArg W.valuation eqn
    · simpa [map_mul,denom V (primePlace_contains A P hP) (primePlace_center A P hP)]
        using congrArg V.valuation eqn
  have regular (x : B) : (x:K) ∈ W := by
    obtain ⟨a,e,_⟩ := compare x
    exact (W.valuation_le_one_iff _).mp (e.trans_le (W.valuation_le_one ⟨a,contains a.2⟩))
  have small (x : B) (h : (x:K) ∈ V.nonunits) : (x:K) ∈ W.nonunits := by
    obtain ⟨a,ew,ev⟩ := compare x
    apply W.mem_nonunits_iff.mpr
    rw [ew,←W.mem_nonunits_iff,center,←primePlace_center A P hP]
    exact V.mem_nonunits_iff.mpr (ev ▸ V.mem_nonunits_iff.mp h)
  apply le_antisymm _ (fun x hx => regular ⟨x,hx⟩)
  intro x hx
  by_contra bad
  have hi := (V.mem_or_inv_mem x).resolve_left bad
  have n := small ⟨x⁻¹,hi⟩ (V.inv_mem_nonunits_iff.mpr (.inr bad))
  exact (W.inv_mem_nonunits_iff.mp n).elim (fun e => bad (e ▸ V.zero_mem)) (fun h => h hx)

end
end ConvexHoles.Tower
