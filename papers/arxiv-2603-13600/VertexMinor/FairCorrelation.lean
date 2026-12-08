import VertexMinor.FairPivot
import VertexMinor.FairCharacter
import VertexMinor.Gram
import VertexMinor.RankEdge

namespace VertexMinor.Fair
set_option backward.isDefEq.respectTransparency false
open Finset Matrix SimpleGraph EvenDegeneracy.Random
open scoped Classical Kronecker
noncomputable section
variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

def mask (a : Pair U→F₂) : Finset (Pair U) := univ.filter fun e=>a e=1

theorem maskGraph_mask (a : Pair U→F₂) : maskGraph (mask a)=decode a := by
  apply congrArg decode
  funext e
  rcases bit_cases (a e) with h|h <;> simp [mask,h]

/-- A pivot mask produces one full vector of edge toggles on the prescribed target. -/
def toggles (B : SimpleGraph W) (X : U×W→F₂) (S : Finset W) : Pair U→F₂ :=
  gramBit (paddedBlock B S) X

omit [Fintype U] [DecidableEq U] [DecidableEq W] in
private theorem component_add (A B : Matrix W W F₂) (X : U×W→F₂) (e : Pair U) :
    gramBit (A-B) X e=gramBit A X e+gramBit B X e := by
  rw [gramBit,sub_mulVec,dotProduct_sub]
  exact CharTwo.sub_eq_add ..

theorem polar_two_masks (B : SimpleGraph W) (S T : Finset W) (a : Pair U→F₂) :
    HasPolar (fun X=>a ⬝ᵥ (toggles B X S+toggles B X T))
      ((decode a).adjMatrix F₂ ⊗ₖ (paddedBlock B S-paddedBlock B T)) := by
  have eq (X : U×W→F₂) : a ⬝ᵥ (toggles B X S+toggles B X T)=
      ∑e∈mask a, gramBit (paddedBlock B S-paddedBlock B T) X e := by
    simp only [dotProduct,toggles,Pi.add_apply,mask,sum_filter]
    apply sum_congr rfl
    intro e _
    rcases bit_cases (a e) with h|h <;> simp [h,component_add]
  intro x y
  simp only [eq]
  rw [←maskGraph_mask a]
  apply gram_polar _ ((padded_symm B S).sub (padded_symm B T))

theorem half_mass {I : Type*} [Fintype I] [DecidableEq I] (x : I→F₂) :
    (iidBits (1/2) (by norm_num) (by norm_num) I).mass x=1/(Fintype.card (I→F₂):ℝ) := by
  have each (b : F₂) : bitMass (1/2) b=1/2 := by unfold bitMass; split <;> norm_num
  change ∏i,bitMass (1/2) (x i)=_
  simp only [each,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,div_pow,one_pow]
  rfl

theorem bias_half {I : Type*} [Fintype I] [DecidableEq I] (f : (I→F₂)→F₂) :
    bias (1/2) (by norm_num) (by norm_num) f=walsh f := by
  unfold bias walsh
  simp only [half_mass,←mul_sum]
  ring

/-- Every factor of two in the polar rank reduces the absolute fair bias by one half. -/
theorem bias_le_pow {I : Type*} [Fintype I] [DecidableEq I] {f : (I→F₂)→F₂} {A : Matrix I I F₂}
    (pol : HasPolar f A) (m : ℕ) (hm : 2*m≤A.rank) :
    bias (1/2) (by norm_num) (by norm_num) f ≤ (1/2:ℝ)^m := by
  rw [bias_half]
  have h := walsh_rank_sq f A pol
  have p : (2:ℝ)^(2*m)≤2^A.rank := pow_le_pow_right₀ (by norm_num) hm
  have w := (mul_le_mul_of_nonneg_left p (sq_nonneg (walsh f))).trans h
  rw [Nat.mul_comm 2 m,pow_mul,←mul_pow] at w
  rw [div_pow,one_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (walsh f*2^m+1)]

theorem mask_correlation (B : SimpleGraph W) (S T : Finset W) (a : Pair U→F₂)
    (l : ℕ) (hl : 2*l≤graphRank (decode a)) :
    bias (1/2) (by norm_num) (by norm_num) (fun X=>a ⬝ᵥ (toggles B X S+toggles B X T))
      ≤((1/2:ℝ)^l)^((S\T).card+(T\S).card) := by
  rw [←pow_mul]
  apply bias_le_pow (polar_two_masks B S T a)
  rw [rank_kronecker,←Nat.mul_assoc]
  exact Nat.mul_le_mul hl (two_mask_rank B S T)

end
end VertexMinor.Fair
