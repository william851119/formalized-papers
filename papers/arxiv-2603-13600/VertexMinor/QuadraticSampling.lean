import VertexMinor.Quadratic
import Mathlib.Algebra.CharP.Two

namespace VertexMinor
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Swap one coordinate with a fresh Bernoulli bit. -/
private def swapBit (i : I) : ((I→Bit)×Bit) ≃ ((I→Bit)×Bit) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv := by rintro ⟨x,b⟩; simp
  right_inv := by rintro ⟨x,b⟩; simp

def bitMean (p : ℝ) (hp : 0≤p) (hq : p≤1) (g : (I→Bit)→ℝ) : ℝ :=
  ∑ x,(iidBits p hp hq I).mass x*g x

theorem bitMean_resample (p : ℝ) (hp : 0≤p) (hq : p≤1) (i : I) (g : (I→Bit)→ℝ) :
    bitMean p hp hq g = bitMean p hp hq (fun x=>∑ b,bitMass p b*g (Function.update x i b)) := by
  let P := iidBits p hp hq I
  let F (z : (I→Bit)×Bit) := P.mass z.1*bitMass p z.2*g z.1
  have mass (x : I→Bit) (b : Bit) : P.mass (Function.update x i b)*bitMass p (x i) =
      P.mass x*bitMass p b := by
    change (∏ j,bitMass p (Function.update x i b j))*_=(∏ j,bitMass p (x j))*_
    rw [←prod_erase_mul (univ:Finset I) _ (mem_univ i)]
    rw [←prod_erase_mul (univ:Finset I) (fun j=>bitMass p (x j)) (mem_univ i)]
    have fix : ∀j∈(univ:Finset I).erase i, Function.update x i b j=x j :=
      fun j hj=>Function.update_of_ne (ne_of_mem_erase hj) ..
    simp only [Function.update_self]
    rw [prod_congr rfl (fun j hj=>congrArg (bitMass p) (fix j hj))]
    ring
  have original : (∑z,F z)=bitMean p hp hq g := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    simp only [F,←sum_mul,←mul_sum,bitMass_sum,mul_one]
    rfl
  rw [←original,←(swapBit i).sum_comp F,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  change P.mass (Function.update x i b)*bitMass p (x i)*_ = _
  rw [mass,mul_assoc]
  rfl

theorem character_product (p : ℝ) (a b : Bit) :
    ∑ x : Bit,bitMass p x*∑ y : Bit,bitMass p y*character (x*y+x*a+y*b) =
      (1-2*p)+p*(1-2*p)*(character a+character b)+2*p^2*character (a*b) := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp only [bit_sum,mul_zero,mul_one,add_zero,zero_add,show (1:Bit)+1=0 by decide] <;>
    norm_num [character,bitMass] <;> ring

end
end VertexMinor
