import Kakeya.Lines
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Kakeya
open Polynomial
noncomputable section
variable {σ F : Type*} [Field F]

theorem lineRestriction_reparam (a b : σ → F) (s u : F) (f : Poly σ F) :
    lineRestriction (linePoint a b s) (u • b) f =
      (lineRestriction a b f).comp (C u*X+C s) := by
  have eq : lineRestriction (linePoint a b s) (u • b) =
      (aeval (R:=F) (C u*X+C s)).toRingHom.comp (lineRestriction a b) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineRestriction]
    · intro j
      simp [lineRestriction,linePoint,Pi.smul_apply,C_add,C_mul]
      ring
  simpa [← comp_eq_aeval] using DFunLike.congr_fun eq f

/-- Replacing the line parameter z with uz+s for any nonzero u preserves all
orders at the corresponding point, including for an identically zero restriction. -/
theorem line_multiplicity_reparam (a b : σ → F) (s u t : F) (hu : u ≠ 0) (m : ℕ) (f : Poly σ F) :
    (X-C t)^m ∣ lineRestriction (linePoint a b s) (u • b) f ↔
      (X-C (u*t+s))^m ∣ lineRestriction a b f := by
  letI : Invertible u := invertibleOfNonzero hu
  let T := algEquivCMulXAddC u s
  have linear : T (X-C (u*t+s)) = C u*(X-C t) := by
    simp [T,← comp_eq_aeval,C_mul,C_add]
    ring
  have unit : IsUnit (C u ^ m : Polynomial F) := ((isUnit_iff_ne_zero.mpr hu).map C).pow _
  rw [lineRestriction_reparam,← map_dvd_iff T (a := (X-C (u*t+s))^m),map_pow,linear,mul_pow,unit.mul_left_dvd]
  simp [T,← comp_eq_aeval]

end
end Kakeya
