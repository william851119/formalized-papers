import ConvexHoles.TowerPlaceFiber

namespace ConvexHoles.Tower
set_option backward.isDefEq.respectTransparency false
open Ideal IsLocalRing
open scoped Classical
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (R : ValuationSubring K) [IsDiscreteValuationRing R]

def ramificationAt (W : PlacesOver (L:=L) R) : ℕ :=
  (maximalIdeal R).ramificationIdx
    (extensionCenter R W.1 W.2)

def inertiaAt (W : PlacesOver (L:=L) R) : ℕ :=
  (maximalIdeal R).inertiaDeg (extensionCenter R W.1 W.2)

variable (L) [IsFractionRing (integralClosure R L) L] [IsDedekindDomain (integralClosure R L)]

instance closureTorsionFree : Module.IsTorsionFree R (integralClosure R L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun a b e => Subtype.ext ((algebraMap K L).injective
      (congrArg (fun t : integralClosure R L => (t:L)) e)))

def allPlaceFintype : Fintype (PlacesOver (L:=L) R) :=
  Fintype.ofEquiv _ (primePlaceEquiv L R)

theorem sum_over_valuations [Fintype (PlacesOver (L:=L) R)] :
    ∑ W : PlacesOver (L:=L) R, ramificationAt R W * inertiaAt R W =
    ∑ q ∈ primesOverFinset (maximalIdeal R) (integralClosure R L),
      (maximalIdeal R).ramificationIdx q *
        (maximalIdeal R).inertiaDeg q := by
  let p := maximalIdeal R
  let S := integralClosure R L
  let g (q : Ideal S) := p.ramificationIdx q * p.inertiaDeg q
  let e := primePlaceEquiv L R
  calc
    _ = ∑ q : p.primesOver S, g q.1 := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = _ := (Finset.sum_subtype (primesOverFinset p S)
      (fun _ => mem_primesOverFinset_iff (IsDiscreteValuationRing.not_a_field R) S) g).symm

section Quadratic
variable {F : Type} [Field F] [CharP F 2] (x : F) [Fact (Irreducible (stepPolynomial x))]

/-- The fundamental identity on the complete finite set of extension
valuations of a base place in the binary tower. -/
theorem quadratic_all_places (B : ValuationSubring F) [IsDiscreteValuationRing B] :
    ∃ inst : Fintype (PlacesOver (L:=AdjoinRoot (stepPolynomial x)) B),
      letI := inst
      ∑ W : PlacesOver (L:=AdjoinRoot (stepPolynomial x)) B, ramificationAt B W * inertiaAt B W = 2 := by
  let M := AdjoinRoot (stepPolynomial x)
  let S := integralClosure B M
  letI : FiniteDimensional F M := stepFinite x
  letI : Algebra.IsSeparable F M := step_field_separable x
  letI : IsDedekindDomain (integralClosure B M) := integralClosure.isDedekindDomain B F M
  letI : IsFractionRing (integralClosure B M) M := IsIntegralClosure.isFractionRing_of_finite_extension B F M S
  letI : Fintype (PlacesOver (L:=M) B) := @allPlaceFintype _ M _ _ _ B _ ‹IsFractionRing (integralClosure B M) M› ‹IsDedekindDomain (integralClosure B M)›
  exact ⟨inferInstance,(@sum_over_valuations _ M _ _ _ B _ ‹IsFractionRing (integralClosure B M) M› ‹IsDedekindDomain (integralClosure B M)› _).trans (step_fiber_sum x B)⟩

end Quadratic
end
end ConvexHoles.Tower
