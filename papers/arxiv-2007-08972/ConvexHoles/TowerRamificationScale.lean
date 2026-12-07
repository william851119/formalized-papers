import ConvexHoles.TowerInertia
import ConvexHoles.ValuationScale

namespace ConvexHoles.Tower
open Ideal IsLocalRing WithZero
open scoped WithZero Classical
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (R : ValuationSubring K) [IsDiscreteValuationRing R]
  [IsFractionRing (integralClosure R L) L] [IsDedekindDomain (integralClosure R L)]

/-- The model prime gives the same normalized valuation on the full
extension field as the maximal ideal of the extension valuation ring. -/
theorem model_valuation_eq (W : PlacesOver (L:=L) R) [IsDiscreteValuationRing W.1]
    (q : IsDedekindDomain.HeightOneSpectrum (integralClosure R L))
    (hq : q.asIdeal=extensionCenter R W.1 W.2) :
    q.valuation L = normalizedValuation W.1 := by
  let S := integralClosure R L
  letI : IsFractionRing S.toSubring L := ‹IsFractionRing (integralClosure R L) L›
  letI : IsDedekindDomain S.toSubring := ‹IsDedekindDomain (integralClosure R L)›
  have h1 := eq_primePlace_of_center S.toSubring q.asIdeal q.ne_bot (q.valuation L).valuationSubring
    (fun x hx => q.valuation_le_one (K:=L) ⟨x,hx⟩)
    (fun a => by
      rw [ValuationSubring.mem_nonunits_iff,←(q.valuation L).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
      exact q.valuation_lt_one_iff_mem (K:=L) a)
  have h2 := eq_primePlace_of_center S.toSubring q.asIdeal q.ne_bot W.1
    (integralClosure_in_place R W.1 W.2)
    (fun a => hq ▸ (center_mem R W.1 W.2 a).symm)
  exact normalized_valuation_unique (q.valuation_surjective (K:=L))
    ((IsDiscreteValuationRing.maximalIdeal W.1).valuation_surjective (K:=L))
    (h1.trans (h2.symm.trans (normalizedValuation_ring W.1).symm))

/-- Restricting the normalized valuation multiplies every order by
the ramification index of the prime in the integral closure. -/
theorem normalized_restriction [Module.Finite R (integralClosure R L)]
    (W : PlacesOver (L:=L) R) [IsDiscreteValuationRing W.1] (x : K) :
    normalizedValuation W.1 (algebraMap K L x) = (normalizedValuation R x) ^ ramificationAt R W := by
  let S := integralClosure R L
  let Q := extensionCenter R W.1 W.2
  letI : Q.IsPrime := extensionCenter_prime R W.1 W.2
  letI : Q.LiesOver (maximalIdeal R) := extensionCenter_liesOver R W.1 W.2
  let q : IsDedekindDomain.HeightOneSpectrum S :=
    ⟨Q,inferInstance,ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) _⟩
  obtain ⟨π,irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have gen := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp irr
  have unif : normalizedValuation R (π:K) = exp (-1:ℤ) :=
    ((IsDiscreteValuationRing.maximalIdeal R).valuation_of_algebraMap π).trans
      ((IsDiscreteValuationRing.maximalIdeal R).intValuation_singleton irr.ne_zero gen)
  let y := algebraMap R S π
  have yn : y ≠ 0 := by
    simpa only [y,map_zero] using (Module.isTorsionFree_iff_algebraMap_injective.mp
      (closureTorsionFree L R)).ne irr.ne_zero
  let n := (Associates.mk q.asIdeal).count (Associates.mk (Ideal.span {y} : Ideal S)).factors
  have value : q.intValuation y = exp (-(n:ℤ)) := q.intValuation_if_neg yn
  have test (m : ℕ) : (maximalIdeal R).map (algebraMap R S) ≤ Q^m ↔ m ≤ n := by
    rw [gen,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
    change y ∈ q.asIdeal^m ↔ _
    rw [←q.intValuation_le_pow_iff_mem,value,exp_le_exp]
    omega
  have idx : ramificationAt R W = n :=
    Ideal.ramificationIdx_spec ((test n).mpr le_rfl) (fun h => Nat.not_succ_le_self _ ((test _).mp h))
  let w := (normalizedValuation W.1).comap (algebraMap K L)
  have same : (normalizedValuation R).valuationSubring = w.valuationSubring := by
    rw [normalizedValuation_ring]
    exact W.2.symm.trans (congrArg (fun V : ValuationSubring L => V.comap (algebraMap K L))
      (normalizedValuation_ring W.1).symm)
  apply valuation_power_of_uniformizer (w:=w) unif same (ramification_inertia_pos R W).1 _ x
  change normalizedValuation W.1 (algebraMap S L y) = _
  rw [←model_valuation_eq R W q rfl,q.valuation_of_algebraMap,idx,value]

end
end ConvexHoles.Tower
