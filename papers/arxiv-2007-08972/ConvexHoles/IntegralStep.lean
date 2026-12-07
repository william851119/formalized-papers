import ConvexHoles.ActualPlaceTree
import ConvexHoles.TowerDifferent
import ConvexHoles.TowerPath

namespace ConvexHoles.Tower
set_option backward.isDefEq.respectTransparency false
open Polynomial Algebra IsLocalRing Ideal
open scoped Polynomial CharTwo
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
noncomputable section

private theorem separableFractionFields (A B K L : Type*) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [IsScalarTower A B L] [Algebra.IsSeparable K L] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  let e := (FractionRing.algEquiv A K).symm
  let f := (FractionRing.algEquiv B L).symm
  exact Algebra.IsSeparable.of_equiv_equiv e.toRingEquiv f.toRingEquiv
    (RingHom.ext (IsFractionRing.algEquiv_commutes e f))

set_option maxHeartbeats 1400000 in
/-- Translation to an integral Artin–Schreier equation forces every
extension of this base place to have ramification index one. -/
theorem integral_step_unramified {K : Type} [Field K] [CharP K 2] (x : K)
    [Fact (Irreducible (stepPolynomial x))] (R : ValuationSubring K) [IsDiscreteValuationRing R]
    (W : PlacesOver (L:=AdjoinRoot (stepPolynomial x)) R) (c : K)
    (regular : x^3-(c^2+c)∈R) : ramificationAt R W=1 := by
  let L := AdjoinRoot (stepPolynomial x)
  let S := integralClosure R L
  letI : CharP L 2 := charP_of_injective_ringHom (AdjoinRoot.of (stepPolynomial x)).injective 2
  letI : CharP R 2 := R.toSubring.subtype.charP Subtype.val_injective 2
  letI : FiniteDimensional K L := stepFinite x
  letI : Algebra.IsSeparable K L := step_field_separable x
  letI : IsDedekindDomain S := integralClosure.isDedekindDomain R K L
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  letI : Module.IsTorsionFree R S := closureTorsionFree L R
  let z : L := AdjoinRoot.root (stepPolynomial x)
  let u : L := z - algebraMap K L c
  let a : R := ⟨_,regular⟩
  have equation : u^2+u=algebraMap R L a := by
    have rel : z^2+z=(algebraMap K L x)^3 := adjoinRoot_tower_equation x
    change (z - algebraMap K L c)^2+(z - algebraMap K L c)=algebraMap K L (x^3-(c^2+c))
    simp only [CharTwo.sub_eq_add,CharTwo.add_sq,map_add,map_pow] at rel ⊢
    linear_combination rel
  have integral : IsIntegral R u := by
    refine ⟨X^2+X-C a,?_,?_⟩
    · rw [add_sub_assoc]
      exact monic_X_pow_add ((degree_X_sub_C_le a).trans_lt (by decide))
    · simpa only [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using equation
  let s : S := ⟨u,integral⟩
  have gen : Algebra.adjoin K {algebraMap S L s}=⊤ := by
    let U := Algebra.adjoin K ({algebraMap S L s} : Set L)
    have root : AdjoinRoot.root (stepPolynomial x) ∈ U := by
      have h := U.add_mem (Algebra.self_mem_adjoin_singleton _ _) (U.algebraMap_mem c)
      simpa [s,u] using h
    apply top_unique
    intro y _
    obtain ⟨b,d,rfl⟩ := pair_coordinates x y
    exact U.add_mem (U.algebraMap_mem b) (U.mul_mem (U.algebraMap_mem d) root)
  have relation : s^2+s=algebraMap R S a := Subtype.ext equation
  have diff := artin_integral_different (A:=R) (B:=S) (K:=K) (L:=L) s gen a relation
  letI : Algebra.IsSeparable (FractionRing R) (FractionRing S) :=
    separableFractionFields R S K L
  let Q : Ideal S := extensionCenter R W.1 W.2
  letI : Q.IsPrime := extensionCenter_prime R W.1 W.2
  letI : Q.LiesOver (maximalIdeal R) := extensionCenter_liesOver R W.1 W.2
  have h := ramification_one_of_unit_different (A:=R) (B:=S) diff Q
    (ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) _)
  rwa [←Q.over_def (maximalIdeal R)] at h

end
end ConvexHoles.Tower
