import Oddtown.CosineBound
import Oddtown.FourierBasic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace Oddtown
open Real Matrix Finset
noncomputable section
variable {p : ℕ} [NeZero p]

/-- The absolute value of the two-point Bernoulli factor is the cosine
of half the angle. -/
private theorem bernoulli_norm (t : ℝ) :
    ‖(1+Complex.exp (2*(t:ℂ)*Complex.I))/2‖ = |Real.cos t| := by
  let z := (t:ℂ)*Complex.I
  have exp_ne : Complex.exp z≠0 := Complex.exp_ne_zero _
  have eq : (1+Complex.exp (2*(t:ℂ)*Complex.I))/2 =
      Complex.exp z * (Real.cos t:ℂ) := by
    rw [Complex.ofReal_cos,Complex.cos,neg_mul,Complex.exp_neg]
    rw [show 2*(t:ℂ)*Complex.I=z+z by dsimp [z]; ring,Complex.exp_add]
    change (1+Complex.exp z*Complex.exp z)/2 = Complex.exp z*((Complex.exp z+(Complex.exp z)⁻¹)/2)
    field_simp
    ring
  rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem character_factor_bound (a : ZMod p) :
    ‖(1+ZMod.stdAddChar (-a))/2‖ ≤
      Real.exp (-(π^2)*(a.valMinAbs.natAbs:ℝ)^2/(2*(p:ℝ)^2)) := by
  let t := -(π*(a.valMinAbs:ℝ)/(p:ℝ))
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have rep : -a = ((-a.valMinAbs:ℤ) : ZMod p) := by simp
  have ev : ZMod.stdAddChar (-a)=Complex.exp (2*(t:ℂ)*Complex.I) := by
    rw [rep,ZMod.stdAddChar_coe]
    congr 1
    dsimp [t]
    push_cast
    ring
  have absolute : (a.valMinAbs.natAbs:ℝ) = |(a.valMinAbs:ℝ)| := by
    rw [Nat.cast_natAbs,Int.cast_abs]
  have double : 2*a.valMinAbs.natAbs≤p := by
    have h := ZMod.natAbs_valMinAbs_le a
    omega
  have range : |t| ≤ π/2 := by
    dsimp [t]
    rw [abs_neg,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos pp,←absolute,
      div_le_div_iff₀ pp (by norm_num)]
    have h : (2:ℝ)*a.valMinAbs.natAbs≤p := by exact_mod_cast double
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  rw [ev,bernoulli_norm]
  refine (abs_cos_bound range).trans_eq ?_
  rw [absolute,sq_abs]
  congr 1
  dsimp [t]
  ring

end
end Oddtown
