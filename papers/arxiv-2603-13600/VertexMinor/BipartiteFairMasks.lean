import VertexMinor.AdaptiveKernel
import CliquePowers.EntropyBits

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical symmDiff
noncomputable section
variable {r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Sample (I J : Type*) (r : ℕ) := Diag r × (I×Fin r→Bit) × (J×Fin r→Bit)

def sampleLaw (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (r : ℕ) :
    Law (Sample I J r) := independentPair (fairBits (Fin r)) (independentPair (fairBits _) (fairBits _))

theorem sample_expect (f : Sample I J r→ℝ) :
    ∑ z,(sampleLaw I J r).mass z*f z =
      ∑ x,(fairBits (Fin r)).mass x * ∑ X,(fairBits (I×Fin r)).mass X *
        ∑ Y,(fairBits (J×Fin r)).mass Y*f (x,X,Y) := by
  simp only [sampleLaw,independentPair,Fintype.sum_prod_type,mul_sum,mul_assoc]

def shifts (B : Sq r) (z : Sample I J r) := maskToggle B z.1 z.2.1 z.2.2

set_option maxHeartbeats 1000000 in
theorem shifts_second_moment (B : Sq r) (a : I×J→Bit) (ha : a≠0) :
    (∑ z,(sampleLaw I J r).mass z*(Fair.maskCoefficient (shifts B z) a)^2) ≤ (7/8:ℝ)^r := by
  rw [Fair.mask_second_moment]
  have final := Fair.mask_distance (T:=Fin r) (3/4:ℝ)
  norm_num at final
  rw [←final]
  simp only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro S _
  apply sum_le_sum
  intro T _
  rw [sample_expect]
  calc _ ≤ ∑ x,(fairBits (Fin r)).mass x*(1/2:ℝ)^(support B S x ∆ support B T x).card := by
           apply sum_le_sum
           intro x _
           apply mul_le_mul_of_nonneg_left _ ((fairBits _).nonneg x)
           exact rectangular_correlation a ha (support B S x) (support B T x)
             (block B S x) (block B T x) (block_unit B S x) (block_unit B T x)
       _ ≤ _ := by
           simp only [support,order_support]
           have h := success_distance S T (offset B S) (offset B T) (offset_past B S) (offset_past B T)
             (z:=(1/2:ℝ)) (by norm_num) (by norm_num)
           norm_num at h
           exact h

/-- Conditional on the fixed part of the auxiliary rectangle, all aligned
target matrices occur except with exponentially small probability. -/
theorem shifts_failure (B : Sq r) :
    prob (sampleLaw I J r) (fun z=>¬Function.Surjective (shifts B z)) ≤
      (2:ℝ)^(2*(Fintype.card I*Fintype.card J))*(7/8:ℝ)^r := by
  apply (Fair.failure_bound (sampleLaw I J r) (shifts B)).trans
  let N := Fintype.card (I×J→Bit)
  let error := (7/8:ℝ)^r
  have sumBound : (∑ a∈univ.erase (0:I×J→Bit),∑ z,(sampleLaw I J r).mass z*
      (Fair.maskCoefficient (shifts B z) a)^2) ≤ (N:ℝ)*error := by
    calc _ ≤ ∑ _a∈univ.erase (0:I×J→Bit),error :=
             sum_le_sum (fun a ha=>shifts_second_moment B a (ne_of_mem_erase ha))
         _ ≤ ∑ _a:I×J→Bit,error := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by dsimp [error]; positivity)
         _ = _ := by simp [N,nsmul_eq_mul]
  calc _ ≤ (N:ℝ)*((N:ℝ)*error) := mul_le_mul_of_nonneg_left sumBound (Nat.cast_nonneg _)
       _ = _ := by
           simp only [N,Fintype.card_fun,ZMod.card,Fintype.card_prod,Nat.cast_pow,Nat.cast_ofNat,error]
           rw [two_mul,pow_add,mul_assoc]

end
end VertexMinor.Bipartite
