import ConvexHoles.TowerPlace
import Mathlib.Algebra.Module.ZMod

namespace ConvexHoles.Tower
open scoped WithZero
noncomputable section

variable {K : Type} [Field K]

abbrev laurentEquiv := FractionRing.algEquiv Series (LaurentSeries Constants)

def laurentAt (f : K →+* FractionRing Series) : K →+* LaurentSeries Constants :=
  laurentEquiv.toRingEquiv.toRingHom.comp f

def discreteAt (f : K →+* FractionRing Series) : Valuation K ℤᵐ⁰ :=
  (Valued.v : Valuation (LaurentSeries Constants) ℤᵐ⁰).comap (laurentAt f)

theorem discreteAt_ring (f : K →+* FractionRing Series) :
    (discreteAt f).valuationSubring=place f := by
  ext x
  change Valued.v (laurentAt f x)≤(1:ℤᵐ⁰) ↔ x∈place f
  rw [LaurentSeries.val_le_one_iff_eq_coe,mem_place_iff]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,laurentEquiv.injective ?_⟩
    rw [laurentEquiv.commutes]
    exact hs.symm
  · rintro ⟨s,hs⟩
    refine ⟨s,?_⟩
    change algebraMap Series (LaurentSeries Constants) s=laurentEquiv (f x)
    rw [hs,laurentEquiv.commutes]

/-- Native coefficients at every integral branch, extended linearly to
the whole field by reading nonnegative coefficients of the Laurent expansion. -/
def nativeCoeff [Module (ZMod 2) K] (f : K →+* FractionRing Series) (n : ℕ) : K →ₗ[ZMod 2] Constants :=
  ((HahnSeries.coeff.addMonoidHom (n:ℤ)).comp (laurentAt f).toAddMonoidHom).toZModLinearMap 2

theorem nativeCoeff_vanish_iff [Module (ZMod 2) K] {f : K →+* FractionRing Series} {x : K}
    (integral : x∈place f) (n : ℕ) :
    (∀ j : Fin n, nativeCoeff f j x=0) ↔ discreteAt f x≤WithZero.exp (-(n:ℤ)) := by
  have regular : Valued.v (laurentAt f x)≤(1:ℤᵐ⁰) := by
    rw [←discreteAt_ring] at integral
    exact integral
  have negative := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero Constants (D:=0)
    (f:=laurentAt f x)).mp (by simpa using regular)
  change _ ↔ Valued.v (laurentAt f x)≤WithZero.exp (-(n:ℤ))
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  constructor
  · intro h j hj
    by_cases neg : j<0
    · exact negative j neg
    obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt neg)
    exact h ⟨m,by exact_mod_cast hj⟩
  · intro h j
    exact h j (by exact_mod_cast j.isLt)

end
end ConvexHoles.Tower
