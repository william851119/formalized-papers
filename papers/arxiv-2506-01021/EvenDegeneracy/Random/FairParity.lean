import EvenDegeneracy.Random.Events
import EvenDegeneracy.Random.Transform

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem fair_parity_prob (b : Bit) : prob (iidBits (1/2) (by norm_num) (by norm_num) I)
    (fun x=>(∑i,x i)=b)=1/2 := by
  have h := parity_mass (1/2) (by norm_num) (by norm_num) (univ : Finset I) b
  norm_num [Fintype.card_ne_zero] at h
  exact h

def fixedLaw (b : Bit) : Law (I→Bit) :=
  condition (iidBits (1/2) (by norm_num) (by norm_num) I) (fun x=>(∑i,x i)=b)
    (by rw [fair_parity_prob]; norm_num)

theorem fixedLaw_exact (b : Bit) : FixedParity (fixedLaw (I:=I) b) b := by
  intro s
  simp only [fixedLaw,condition,fair_parity_prob (I:=I) b]
  have fair (z : Bit) : bitMass (1/2) z=1/2 := by unfold bitMass; split <;> norm_num
  simp only [iidBits,fair,prod_const,card_univ]
  split <;> simp [div_eq_mul_inv,mul_comm]

theorem fixed_of_mass_bounds (ε : ℝ) (small : ε<1) (P : Law (I→Bit)) (b : Bit)
    (off : ∀s,(∑i,s i)≠b → P.mass s=0)
    (bounds : ∀s,(∑i,s i)=b →
      (1-ε)*(2/(2:ℝ)^Fintype.card I) ≤ P.mass s ∧ (1-ε)*P.mass s ≤ 2/(2:ℝ)^Fintype.card I) :
    FixParityUniform ε P b := by
  refine ⟨fixedLaw b,fixedLaw_exact b,close_of_mul_bounds small _ _ ?_ ?_⟩
  · intro s
    rw [fixedLaw_exact]
    by_cases hs : (∑i,s i)=b
    · simpa only [hs,if_true] using (bounds s hs).1
    · simp [hs,off s hs]
  · intro s
    rw [fixedLaw_exact]
    by_cases hs : (∑i,s i)=b
    · simpa only [hs,if_true] using (bounds s hs).2
    · simp [hs,off s hs]

end
end EvenDegeneracy.Random
