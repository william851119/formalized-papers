import ConvexHoles.DistinguishedPlaces
import ConvexHoles.IntegralStep
import ConvexHoles.RationalAxis
import ConvexHoles.EscapeCount

namespace ConvexHoles.Tower
open WithZero
open scoped WithZero Classical
noncomputable section

private theorem normalization_onto {K : Type*} [Field K] (q : DiscretePlaces K) :
    Function.Surjective (normalizedValuation q.1) :=
  (IsDiscreteValuationRing.maximalIdeal q.1).valuation_surjective (K:=K)

private theorem place_eq_of_normalization {K : Type*} [Field K] {p q : DiscretePlaces K}
    (e : normalizedValuation p.1=normalizedValuation q.1) : p=q :=
  Subtype.ext ((normalizedValuation_ring _).symm.trans
    ((congrArg Valuation.valuationSubring e).trans (normalizedValuation_ring _)))

/-- The local data for Garcia–Stichtenoth are realized by the actual
fields and all their discrete places, including both branches above zero. -/
def concretePlaceModel : PlaceModel actualPlaceTree where
  v _ p := normalizedValuation p.1
  positive n q := by
    obtain ⟨r,i⟩ := place_indices_pos (K:=(level n).carrier) q
    let T := actualPlaceTree
    let p := T.parent n q
    have hq : q∈T.fiber n p := (T.mem_fiber n p q).mpr rfl
    have bound : T.ramification n q*T.inertia n q ≤ 2 := by
      rw [←T.fundamental n p]
      exact Finset.single_le_sum (fun t _ => Nat.zero_le (T.ramification n t*T.inertia n t)) hq
    exact ⟨r,(Nat.le_mul_of_pos_right _ i).trans bound,i⟩
  restrict n q a := place_restriction (K:=(level n).carrier) q a
  integralIndex n q c h := by
    let p := actualPlaceTree.parent n q
    have mem : _ ∈ (normalizedValuation p.1).valuationSubring := h
    rw [normalizedValuation_ring] at mem
    exact integral_step_unramified (level n).x p.1 (placeAsChild (K:=(level n).carrier) q) c mem
  zeroPlace := zeroPlace
  escape := escapePlace
  infinity := infinityPlace
  baseZero p := by
    have low : normalizedValuation (zeroPlace 0).1 (level 0).x<1 := by
      rw [normalized_base_zero,←exp_zero (M:=ℤ),exp_lt_exp]; decide
    refine ⟨fun h => ?_,fun e => e ▸ low⟩
    exact place_eq_of_normalization (rational_zero_unique _ _ (normalization_onto p)
      (normalization_onto (zeroPlace 0)) h low).1
  baseInfinity p := by
    have norm : normalizedValuation (infinityPlace 0).1=base.infinity := normalize_placeOfNormalized _ _
    have high : 1<normalizedValuation (infinityPlace 0).1 (level 0).x := by
      rw [norm]
      change 1<base.infinity base.x
      rw [base.simple,←exp_zero (M:=ℤ),exp_lt_exp]; decide
    refine ⟨fun h => ?_,fun e => e ▸ high⟩
    exact place_eq_of_normalization ((rational_pole_unique _ (normalization_onto p) h).trans norm.symm)
  normalizedZero := normalized_base_zero
  infinityVal _ := normalize_placeOfNormalized _ _
  zeroDegree := zero_degree
  zeroParent := zero_parent
  escapeParent := escape_parent
  zeroRoot := zero_root
  escapeRoot := escape_root
  infinityParent := infinity_parent

/-- At every level the distinguished pole and the finite simple poles
have total degree 2^⌊(n+1)/2⌋. At each other pole, a translation of the
Artin–Schreier equation is integral. -/
theorem concrete_pole_partition (n : ℕ) :
    ∃ S : Finset (TowerPlaces n), infinityPlace n ∉ S ∧
      1+(∑ p ∈ S, Nat.log 2 (Nat.card (IsLocalRing.ResidueField p.1)))=2^((n+1)/2) ∧
      (∀ p : TowerPlaces n, p=infinityPlace n ∨ p∈S →
        normalizedValuation p.1 (level n).x=exp (1:ℤ)) ∧
      (∀ p : TowerPlaces n, p≠infinityPlace n → p∉S → 1<normalizedValuation p.1 (level n).x →
        ∃ c : (level n).carrier, normalizedValuation p.1 ((level n).x^3-(c^2+c))≤1) :=
  concretePlaceModel.simple_pole_partition n

end
end ConvexHoles.Tower
