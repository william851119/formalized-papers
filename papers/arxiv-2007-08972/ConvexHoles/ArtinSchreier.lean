import ConvexHoles.LocalJets
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FinCases

namespace ConvexHoles
open PowerSeries
open scoped Classical
noncomputable section

private theorem square_bitField (b : BitField) : b^2=b := by
  fin_cases b <;> decide

/-- Frobenius doubles the exponents of a binary formal power series. -/
theorem formal_square (f : FormalBits) : f^2=f.expand 2 (by decide) := by
  have frob : frobenius BitField 2=RingHom.id _ := by
    ext b; exact square_bitField b
  have H := MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=BitField) 2 (by decide)
    (f:=f)
  rw [frob,MvPowerSeries.map_id] at H
  exact H.symm

private def artinCoeff (f : FormalBits) (n : ℕ) : BitField :=
  if h : n=0 then 0 else
    f.coeff n - (if 2∣n then artinCoeff f (n/2) else 0)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- The branch with zero constant coefficient of y²+y=f for f(0)=0.
The other branch adds the constant one. -/
def artinSchreierRoot (f : FormalBits) : FormalBits := PowerSeries.mk (artinCoeff f)

@[simp] theorem root_constant (f : FormalBits) : constantCoeff (artinSchreierRoot f)=0 := by
  rw [← coeff_zero_eq_constantCoeff,artinSchreierRoot,coeff_mk,artinCoeff]
  simp

theorem artinSchreierRoot_equation (f : FormalBits) (van : constantCoeff f = 0) :
    (artinSchreierRoot f)^2+artinSchreierRoot f=f := by
  ext n
  rw [map_add,formal_square,PowerSeries.coeff_expand]
  simp only [artinSchreierRoot,coeff_mk]
  by_cases h : n=0
  · subst n; rw [artinCoeff]; simpa [coeff_zero_eq_constantCoeff] using van.symm
  · conv_lhs => rhs; rw [artinCoeff]
    simp [h]

end
end ConvexHoles
