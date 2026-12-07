import Oddtown.CharacterBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Oddtown
open Finset Matrix Real
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} [NeZero p]

/-- Unnormalized forward Fourier transform on the finite prime-field space. -/
def transform (f : (J→ZMod p) → ℂ) (ξ : J→ZMod p) : ℂ :=
  ∑ x, f x * ZMod.stdAddChar (-(x ⬝ᵥ ξ))

theorem character_sum {κ : Type*} (U : Finset κ) (a : κ→ZMod p) :
    ZMod.stdAddChar (∑ i∈U,a i) = ∏ i∈U,ZMod.stdAddChar (a i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i U hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem mean_by_support (L : Matrix I J (ZMod p)) (g : (J→ZMod p)→ℂ) :
    ∑ x, (binaryMass L x : ℂ)*g x = (∑ U : Finset I, g (rowSum L U)) / 2^Fintype.card I := by
  classical
  have one (x : J→ZMod p) : (binaryMass L x : ℂ)*g x =
      (∑ _U∈univ.filter (fun U : Finset I => rowSum L U=x), g x) / 2^Fintype.card I := by
    simp [binaryMass,div_mul_eq_mul_div]
  simp_rw [one]
  rw [←sum_div]
  congr 1
  calc _ = ∑ x, ∑ U∈univ.filter (fun U : Finset I => rowSum L U=x), g (rowSum L U) := by
         apply sum_congr rfl
         intro x _
         exact sum_congr rfl (fun U h => congrArg g (mem_filter.mp h).2.symm)
       _ = _ := sum_fiberwise_of_maps_to (fun U _ => mem_univ (rowSum L U)) _

/-- Independent binary choices factor the Fourier transform into one
two-point factor for each row. -/
theorem transform_binaryMass (L : Matrix I J (ZMod p)) (ξ : J→ZMod p) :
    transform (fun x => (binaryMass L x:ℂ)) ξ = ∏ i, (1+ZMod.stdAddChar (-(L i ⬝ᵥ ξ)))/2 := by
  classical
  unfold transform
  rw [mean_by_support,prod_div_distrib]
  simp only [prod_const,card_univ]
  congr 1
  rw [prod_one_add,powerset_univ]
  apply sum_congr rfl
  intro U _
  rw [rowSum,sum_dotProduct,←sum_neg_distrib,character_sum]

/-- Proposition 3.6. The Fourier decay estimate uses the centered lift
of every row dot product, including the possible half-turn at p=2. -/
theorem proposition3_6 (L : Matrix I J (ZMod p)) (ξ : J→ZMod p) :
    ‖transform (fun x => (binaryMass L x:ℂ)) ξ‖ ≤
      Real.exp (-(π^2)*(energy L ξ:ℝ)/(2*(p:ℝ)^2)) := by
  rw [transform_binaryMass,norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => character_factor_bound (L i ⬝ᵥ ξ))).trans_eq ?_
  rw [←Real.exp_sum]
  congr 1
  simp only [energy,Nat.cast_sum,Nat.cast_pow,←sum_div,←mul_sum]

end
end Oddtown
