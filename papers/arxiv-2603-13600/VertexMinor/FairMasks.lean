import VertexMinor.FairMoments
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace VertexMinor.Fair
open Finset Matrix CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical symmDiff
noncomputable section
variable {I J Ω T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] [Fintype Ω]

omit [DecidableEq I] [Nonempty J] in
private theorem expand_mask (Y : J→I→F₂) (a : I→F₂) :
    (maskCoefficient Y a)^2=
      (∑ s,∑t,character (a ⬝ᵥ (Y s+Y t)))/(Fintype.card J:ℝ)^2 := by
  rw [maskCoefficient,div_pow,pow_two (∑_,_)]
  simp only [sum_mul,mul_sum,←character_add,←dotProduct_add]
  exact congrArg (·/(Fintype.card J:ℝ)^2) sum_comm

omit [DecidableEq I] [Nonempty J] in
/-- The required second moment averages pairwise character correlations over
two independent choices of the pivot set. -/
theorem mask_second_moment (P : Law Ω) (Y : Ω→J→I→F₂) (a : I→F₂) :
    (∑x,P.mass x*(maskCoefficient (Y x) a)^2) =
      (∑ s,∑t,∑x,P.mass x*character (a ⬝ᵥ (Y x s+Y x t)))/(Fintype.card J:ℝ)^2 := by
  simp only [expand_mask,←mul_div_assoc]
  simp only [div_eq_mul_inv,←sum_mul,mul_sum]
  congr 1
  rw [sum_comm (s:=(univ : Finset Ω))]
  apply sum_congr rfl
  intro s _
  exact sum_comm

/-- Averaging a Hamming-distance power over two independent uniform masks. -/
theorem mask_distance [Fintype T] [DecidableEq T] (z : ℝ) :
    (∑ s : Finset T,∑ t : Finset T, z^(s ∆ t).card)/(Fintype.card (Finset T):ℝ)^2=
      ((1+z)/2)^Fintype.card T := by
  have inner (s : Finset T) : ∑t : Finset T,z^(s ∆ t).card=(1+z)^Fintype.card T := by
    let e : Finset T ≃ Finset T := ⟨fun t=>s ∆ t,fun t=>s ∆ t,
      fun _=>symmDiff_symmDiff_cancel_left ..,fun _=>symmDiff_symmDiff_cancel_left ..⟩
    calc ∑t : Finset T,z^(s ∆ t).card=∑t : Finset T,z^t.card := Equiv.sum_comp e (fun t=>z^t.card)
         _ = _ := by simpa using (prod_one_add (f:=fun _:T=>z) (univ:Finset T)).symm
  simp only [inner,sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  field_simp

theorem failure_bound (P : Law Ω) (Y : Ω→J→I→F₂) :
    prob P (fun x=>¬Function.Surjective (Y x)) ≤
      (Fintype.card (I→F₂):ℝ) * ∑a∈univ.erase 0,∑x,P.mass x*(maskCoefficient (Y x) a)^2 := by
  let N : ℝ := Fintype.card (I→F₂)
  have localBound (x : Ω) : (if ¬Function.Surjective (Y x) then P.mass x else 0)≤
      N*∑a∈univ.erase 0,P.mass x*(maskCoefficient (Y x) a)^2 := by
    rw [←mul_sum,mul_left_comm]
    split
    · rename_i miss
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (missing_energy (Y x) miss) (P.nonneg x)
    · exact mul_nonneg (P.nonneg x) (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _=>sq_nonneg _)))
  calc _ = ∑x, if ¬Function.Surjective (Y x) then P.mass x else 0 := by
          apply sum_congr rfl
          intro x _
          by_cases h : Function.Surjective (Y x) <;> simp [h]
       _ ≤ ∑x,N*∑a∈univ.erase 0,P.mass x*(maskCoefficient (Y x) a)^2 := sum_le_sum (fun x _=>localBound x)
       _ = _ := by rw [←mul_sum,sum_comm]

end
end VertexMinor.Fair
