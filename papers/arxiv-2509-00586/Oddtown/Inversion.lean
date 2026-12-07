import Oddtown.FourierLaw
import Oddtown.ProductCharacters

namespace Oddtown
open Finset Matrix AddChar
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} [NeZero p]

/-- Character orthogonality on the product group gives Fourier inversion. -/
theorem inversion (f : (J→ZMod p)→ℂ) (x : J→ZMod p) :
    ∑ ξ, transform f ξ*ZMod.stdAddChar (x ⬝ᵥ ξ) = (p:ℂ)^Fintype.card J*f x :=
  product_inversion _ ZMod.injective_stdAddChar f x

theorem transform_binary_zero (L : Matrix I J (ZMod p)) :
    transform (fun x => (binaryMass L x:ℂ)) 0 = 1 := by
  rw [transform_binaryMass]
  simp [map_zero_eq_one]

/-- Pointwise almost-uniformity on an admissible column submatrix. -/
theorem binaryMass_le (L : Matrix I J (ZMod p)) {σ : ℝ} (good : Admissible L σ)
    (x : J→ZMod p) : binaryMass L x ≤ 1/(p:ℝ)^Fintype.card J +
      Real.exp (-(Real.pi^2)*σ/(2*(p:ℝ)^2)) := by
  classical
  let N : ℝ := (p:ℝ)^Fintype.card J
  let E := Real.exp (-(Real.pi^2)*σ/(2*(p:ℝ)^2))
  let f := fun y => (binaryMass L y:ℂ)
  have pp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have np : 0<N := by dsimp [N]; positivity
  have ep : 0≤E := (Real.exp_pos _).le
  have mass : 0≤binaryMass L x := by unfold binaryMass; positivity
  have term (ξ : J→ZMod p) : ‖transform f ξ*ZMod.stdAddChar (x ⬝ᵥ ξ)‖ ≤
      (if ξ=0 then 1 else 0)+E := by
    rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
    split_ifs with h
    · subst ξ
      simpa [f,transform_binary_zero] using ep
    · rw [zero_add]
      refine (proposition3_6 L ξ).trans (Real.exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left (good ξ h).le (neg_nonpos.mpr (sq_nonneg _))) (by positivity)
  have eq := congrArg norm (inversion f x)
  rw [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg mass] at eq
  have b := (norm_sum_le _ _).trans (sum_le_sum (fun ξ (_ : ξ∈(univ:Finset (J→ZMod p))) => term ξ))
  rw [eq] at b
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fun,ZMod.card,nsmul_eq_mul,Nat.cast_pow] at b
  change N*binaryMass L x≤1+N*E at b
  change binaryMass L x≤1/N+E
  calc _ ≤ (1+N*E)/N := (le_div_iff₀ np).mpr (by simpa only [mul_comm] using b)
       _ = _ := by field_simp

end
end Oddtown
