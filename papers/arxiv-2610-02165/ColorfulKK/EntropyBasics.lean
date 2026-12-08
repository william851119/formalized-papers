import ColorfulKK.EntropyEquality
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace ColorfulKK.Entropy
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

theorem definition2_1 (P : Law X) : bits P=∑x∈support P,-(P.mass x*logb 2 (P.mass x)) := by
  rw [bits,nats,sum_div]
  have point (x : X) : term (P.mass x)/log 2= -(P.mass x*logb 2 (P.mass x)) := by
    simp [term,logb]; ring
  simp only [point]
  apply (sum_subset (subset_univ _) ?_).symm
  intro x _ off
  have zero := le_antisymm (not_lt.mp ((mem_support P x).not.mp off)) (P.nonneg x)
  simp [zero]

theorem proposition2_2 (P : Law X) :
    bits P≤logb 2 (support P).card ∧
    (bits P=logb 2 (support P).card ↔ ∀x∈support P,P.mass x=((support P).card:ℝ)⁻¹) := by
  have pos : 0<log 2 := log_pos (by norm_num)
  simpa only [bits,logb,div_le_div_iff_of_pos_right pos,div_left_inj' pos.ne'] using support_bound P

theorem definition2_3 (P : Law Ω) (x : Ω→X) (y : Ω→Y) :
    given P y x/log 2=∑a,(push P x).mass a*(givenAt P y x a/log 2) :=
  KKEntropy.definition2_6 P y x

theorem proposition2_4 {d : ℕ} {E : Fin d→Type*} [∀i,Fintype (E i)] (P : Law Ω) (x : Ω→∀i,E i) :
    bits (push P x)=∑i,given P (fun a=>x a i) (fun a=>prefixVector (x a) i.val)/log 2 :=
  proposition6_general P x

end
end ColorfulKK.Entropy
