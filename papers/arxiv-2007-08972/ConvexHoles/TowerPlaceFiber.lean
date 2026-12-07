import ConvexHoles.TowerPrimePlace
import ConvexHoles.TowerRestriction

namespace ConvexHoles.Tower
open Ideal IsLocalRing
open scoped Classical
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (R : ValuationSubring K) [IsDiscreteValuationRing R]

abbrev PlacesOver := {W : ValuationSubring L // W.comap (algebraMap K L) = R}

variable (L) [IsFractionRing (integralClosure R L) L] [IsDedekindDomain (integralClosure R L)]

/-- The two descriptions of a fiber agree: primes over the maximal
ideal and all valuations on L restricting to R. -/
def primePlaceEquiv : ↥(primesOver (maximalIdeal R) (integralClosure R L)) ≃ PlacesOver (L:=L) R := by
  let S := integralClosure R L
  let p := maximalIdeal R
  letI : IsFractionRing S.toSubring L := ‹IsFractionRing (integralClosure R L) L›
  letI : IsDedekindDomain S.toSubring := ‹IsDedekindDomain (integralClosure R L)›
  letI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun a b e => Subtype.ext ((algebraMap K L).injective (congrArg (fun t : S => (t:L)) e)))
  have nz : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  let fromPrime (q : ↥(primesOver p S)) : ValuationSubring L :=
    haveI := q.2.1
    primePlace S.toSubring q.1 (ne_bot_of_mem_primesOver nz q.2)
  have center (q : ↥(primesOver p S)) (a : S) :
      (a:L) ∈ (fromPrime q).nonunits ↔ a ∈ q.1 := by
    letI := q.2.1
    exact primePlace_center S.toSubring q.1 _ a
  have contains (q : ↥(primesOver p S)) : S.toSubring ≤ (fromPrime q).toSubring := by
    letI := q.2.1
    exact primePlace_contains S.toSubring q.1 _
  have overPlace (q : ↥(primesOver p S)) : (fromPrime q).comap (algebraMap K L)=R := by
    letI := q.2.2
    apply restriction_of_center
    · exact fun a => contains q (algebraMap R S a).2
    · exact fun a => (center q (algebraMap R S a)).trans ((q.1.mem_of_liesOver p a).symm)
  refine
    { toFun := fun q => ⟨fromPrime q,overPlace q⟩
      invFun := fun W => ⟨extensionCenter R W.1 W.2,extensionCenter_prime R W.1 W.2,
        extensionCenter_liesOver R W.1 W.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    apply Subtype.ext
    ext a
    exact (center_mem R (fromPrime q) (overPlace q) a).trans (center q a)
  · intro W
    apply Subtype.ext
    letI := extensionCenter_prime R W.1 W.2
    letI := extensionCenter_liesOver R W.1 W.2
    exact (eq_primePlace_of_center S.toSubring (extensionCenter R W.1 W.2)
      (ne_bot_of_liesOver_of_ne_bot nz _) W.1
      (integralClosure_in_place R W.1 W.2) (fun a => (center_mem R _ _ a).symm)).symm

end
end ConvexHoles.Tower
