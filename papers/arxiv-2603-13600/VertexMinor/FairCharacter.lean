import VertexMinor.FairRank
import VertexMinor.Quadratic
import EvenDegeneracy.Random.Bits
import Mathlib.FieldTheory.Finiteness

namespace VertexMinor.Fair
set_option backward.isDefEq.respectTransparency false
open Finset Matrix Module EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean sign of a bit-valued function under uniformly independent input bits. -/
def walsh (f : (I→F₂)→F₂) : ℝ := (∑ x,character (f x))/Fintype.card (I→F₂)

theorem dot_orthogonal (u : I→F₂) : (∑ x:I→F₂,character (x ⬝ᵥ u)) =
    if u=0 then (Fintype.card (I→F₂):ℝ) else 0 := by
  by_cases zero : u=0
  · subst u
    simp [character]
  · rw [if_neg zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
    simp only [dotProduct,character_sum]
    rw [←Fintype.prod_sum (fun i (b : F₂)=>character (b*u i))]
    apply prod_eq_zero (mem_univ i)
    have one := (bit_cases (u i)).resolve_left hi
    rw [bit_sum,one]
    norm_num [character]

omit [DecidableEq I] in
private theorem pair_sign (f : (I→F₂)→F₂) (A : Matrix I I F₂)
    (polar : HasPolar f A) (x y : I→F₂) :
    character (f x)*character (f (x+y))=
      character (f y+f 0)*character (x ⬝ᵥ (A *ᵥ y)) := by
  rw [←character_add,←character_add,←polar x y]
  congr 1
  have twice (z : F₂) : z+z=0 := by rcases bit_cases z with rfl|rfl <;> rfl
  linear_combination -twice (f y) - twice (f 0)

/-- Squaring the mean and translating one summation variable turns each inner sum
into a linear character. Only the radical of the polar matrix contributes. -/
theorem walsh_rank_sq (f : (I→F₂)→F₂) (A : Matrix I I F₂)
    (polar : HasPolar f A) :
    (walsh f)^2*(2:ℝ)^A.rank≤1 := by
  let N := Fintype.card (I→F₂)
  have pair : (∑ x,character (f x))^2 = ∑ y,character (f y+f 0)*
      (if A *ᵥ y=0 then (N:ℝ) else 0) := by
    rw [pow_two,sum_mul]
    calc ∑ x,character (f x)*(∑y,character (f y)) =
          ∑ x,∑ y,character (f x)*character (f (x+y)) := by
            apply sum_congr rfl
            intro x _
            rw [←mul_sum]
            exact congrArg (character (f x)*·) (Equiv.sum_comp (Equiv.addLeft x) (fun y=>character (f y))).symm
         _ = _ := by
           simp_rw [pair_sign f A polar]
           rw [sum_comm]
           simp only [←mul_sum,dot_orthogonal,N]
  let K := LinearMap.ker A.mulVecLin
  have small : (∑ x,character (f x))^2 ≤ (Fintype.card K:ℝ)*N := by
    rw [pair]
    calc _ ≤ ∑y:I→F₂, if y∈K then (N:ℝ) else 0 := by
          apply sum_le_sum
          intro y _
          by_cases yes : y∈K
          · have test : A *ᵥ y=0 := yes
            rw [if_pos yes,if_pos test]
            apply le_of_le_of_eq (mul_le_mul_of_nonneg_right (show character (f y+f 0)≤1 by
              unfold character; split <;> norm_num) (by positivity)) (one_mul _)
          · have test : A *ᵥ y≠0 := yes
            simp [test,yes]
         _ = _ := by rw [←sum_filter]; simp [Fintype.card_subtype]
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at dim
  change A.rank+Module.finrank F₂ K=Fintype.card I at dim
  have counts : Fintype.card K*2^A.rank=N := by
    rw [Module.card_eq_pow_finrank (K:=F₂),ZMod.card,←pow_add,add_comm]
    change 2^(A.rank+Module.finrank F₂ K)=Fintype.card (I→F₂)
    rw [dim,Fintype.card_fun,ZMod.card]
  have realCounts : (Fintype.card K:ℝ)*(2:ℝ)^A.rank=N := by exact_mod_cast counts
  have np : 0<(N:ℝ) := by exact_mod_cast Fintype.card_pos
  change ((∑x,character (f x))/(N:ℝ))^2*2^A.rank≤1
  rw [div_pow,div_mul_eq_mul_div]
  apply (div_le_one (by positivity)).mpr
  calc _ ≤ ((Fintype.card K:ℝ)*N)*2^A.rank := mul_le_mul_of_nonneg_right small (by positivity)
       _ = _ := by rw [mul_right_comm,realCounts]; ring

end
end VertexMinor.Fair
