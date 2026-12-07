import ConvexHoles.TowerRestriction
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

namespace ConvexHoles.Tower
open scoped WithZero
noncomputable section

variable {K L : Type*} [Field K] [Field L]

def normalizedValuation (R : ValuationSubring K) [IsDiscreteValuationRing R] : Valuation K ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal R).valuation K

theorem normalizedValuation_ring (R : ValuationSubring K) [IsDiscreteValuationRing R] :
    (normalizedValuation R).valuationSubring=R := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,e⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A:=R) (K:=K) hx
    exact e ▸ a.2
  · intro hx
    exact (IsDiscreteValuationRing.maximalIdeal R).valuation_le_one (K:=K) ⟨x,hx⟩

theorem dvr_ne_top (W : ValuationSubring L) [IsDiscreteValuationRing W] : W ≠ ⊤ := by
  intro top
  have trivialVal := (normalizedValuation W).valuationSubring_eq_top_iff.mp
    ((normalizedValuation_ring W).trans top)
  exact trivialVal (inferInstanceAs
    (((IsDiscreteValuationRing.maximalIdeal W).valuation L).IsNontrivial))

variable [Algebra K L] [Algebra.IsIntegral K L]

theorem comap_ne_top (W : ValuationSubring L) (proper : W ≠ ⊤) :
    W.comap (algebraMap K L) ≠ ⊤ := by
  intro e
  have contained (a : K) : algebraMap K L a ∈ W :=
    show a ∈ W.comap (algebraMap K L) from e ▸ trivial
  letI : Algebra K W := ((algebraMap K L).codRestrict W.toSubring contained).toAlgebra
  letI : IsScalarTower K W L := .of_algebraMap_eq (fun _ => rfl)
  apply proper
  apply top_unique
  intro x _
  have h : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨a,e⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=W) (K:=L)).mp h.tower_top
  exact e ▸ a.2

/-- Restriction gives an actual parent DVR for every discrete place of a
finite algebraic function-field extension. -/
theorem comap_dvr (W : ValuationSubring L) [IsDiscreteValuationRing W] :
    IsDiscreteValuationRing (W.comap (algebraMap K L)) := by
  let v := (normalizedValuation W).comap (algebraMap K L)
  have e : v.valuationSubring = W.comap (algebraMap K L) :=
    (congrArg (fun S : ValuationSubring L => S.comap (algebraMap K L)) (normalizedValuation_ring W))
  haveI : v.IsNontrivial := by
    by_contra h
    exact comap_ne_top W (dvr_ne_top W) (e.symm.trans (v.valuationSubring_eq_top_iff.mpr h))
  rw [←e]
  infer_instance

end
end ConvexHoles.Tower
