import VertexMinor.FreshEdges
import Mathlib.Analysis.Complex.ExponentialBounds

namespace VertexMinor.FreshEdges
open Finset Real EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X]

def hits (x : I→X) (a : X) := (univ : Finset I).filter (fun i=>x i=a)

omit [Fintype X] in
@[simp] theorem mem_hits {x : I→X} {a : X} {i : I} : i∈hits x a ↔ x i=a := by simp [hits]

variable [DecidableEq I]

/-- Probability generating function of the number of rows equal to a specified vector. -/
theorem hits_moment (P : Law X) (a : X) (t : ℝ) :
    (∑ z : I→X,(independentBlocks (fun _ : I=>P)).mass z*t^(hits z a).card)=
      (1-P.mass a+P.mass a*t)^Fintype.card I := by
  let g (z : X) := if z=a then t else 1
  have pgf (z : I→X) : t^(hits z a).card=∏i,g (z i) := by simp [g,hits,prod_ite]
  have each : (∑ x,P.mass x*g x)=1-P.mass a+P.mass a*t := by
    have one (x : X) : P.mass x*g x=P.mass x+(if x=a then P.mass a*(t-1) else 0) := by
      by_cases eq : x=a <;> simp [g,eq]
      ring
    simp only [one,sum_add_distrib,sum_ite_eq',mem_univ,if_true,P.total]
    ring
  simp_rw [pgf]
  change (∑ z : I→X,(∏i,P.mass (z i))*∏i,g (z i))=_
  simp_rw [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (_ : I) x=>P.mass x*g x)]
  simp [each]

theorem no_hits (P : Law X) (a : X) :
    prob (independentBlocks (fun _ : I=>P)) (fun z=>(hits z a).card=0)=(1-P.mass a)^Fintype.card I := by
  have h := hits_moment (I:=I) P a 0
  simp only [mul_zero,add_zero] at h
  rw [←h]
  apply sum_congr rfl
  intro z _
  by_cases zero : (hits z a).card=0 <;> simp [zero]

/-- The multiplicative lower-tail bound used in Lemma A.3, with the source constant 1/8. -/
theorem half_tail (P : Law X) (a : X) :
    let μ := (Fintype.card I:ℝ)*P.mass a
    prob (independentBlocks (fun _ : I=>P)) (fun z=>((hits z a).card:ℝ)<μ/2) ≤ exp (-μ/8) := by
  let μ := (Fintype.card I:ℝ)*P.mass a
  change _ ≤ exp (-μ/8)
  let Q := independentBlocks (fun _ : I=>P)
  let t := exp (-1)
  have markov : prob Q (fun z=>((hits z a).card:ℝ)<μ/2) ≤ exp (μ/2)*∑z,Q.mass z*t^(hits z a).card := by
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    by_cases small : ((hits z a).card:ℝ)<μ/2
    · rw [if_pos small]
      have weight : 1≤exp (μ/2)*t^(hits z a).card := by
        rw [←exp_nat_mul,←exp_add]
        apply one_le_exp
        linarith
      nlinarith [mul_le_mul_of_nonneg_left weight (Q.nonneg z)]
    · rw [if_neg small]
      exact mul_nonneg (exp_pos _).le (mul_nonneg (Q.nonneg z) (pow_nonneg (exp_pos _).le _))
  have moment := hits_moment (I:=I) P a t
  have upper : 1-P.mass a+P.mass a*t≤exp (P.mass a*(t-1)) := by
    linarith [Real.add_one_le_exp (P.mass a*(t-1))]
  have nonneg : 0≤1-P.mass a+P.mass a*t := by
    have le : P.mass a≤1 := (single_le_sum (s:=univ) (fun i _=>P.nonneg i) (mem_univ a)).trans_eq P.total
    exact add_nonneg (sub_nonneg.mpr le) (mul_nonneg (P.nonneg a) (exp_pos _).le)
  have small : t≤3/8 := by
    dsimp [t]
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.exp_one_gt_d9]
  calc
    _ ≤ _ := markov
    _ = exp (μ/2)*(1-P.mass a+P.mass a*t)^Fintype.card I := congrArg (exp (μ/2)*·) moment
    _ ≤ exp (μ/2)*(exp (P.mass a*(t-1)))^Fintype.card I :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg upper _) (exp_pos _).le
    _ ≤ exp (-μ/8) := by
      rw [←exp_nat_mul,←exp_add,exp_le_exp]
      dsimp [μ]
      have w : 0≤(Fintype.card I:ℝ)*P.mass a := mul_nonneg (by positivity) (P.nonneg a)
      nlinarith [mul_nonneg w (sub_nonneg.mpr small)]

variable {J : Type*} [Fintype J] [DecidableEq J]
def singletonRow (j : J) (i : J) : Bit := if i=j then 1 else 0

theorem singletonRow_mass (p : ℝ) (hp : 0≤p) (hq : p≤1) (j : J) :
    (iidBits p hp hq J).mass (singletonRow j)=p*(1-p)^(Fintype.card J-1) := by
  change (∏ i,bitMass p (singletonRow j i))=_
  rw [←mul_prod_erase _ _ (mem_univ j)]
  have eq (i : J) (hi : i∈(univ : Finset J).erase j) : bitMass p (singletonRow j i)=1-p := by
    simp [singletonRow,(mem_erase.mp hi).1,bitMass]
  rw [prod_congr rfl eq]
  simp [bitMass,singletonRow]

theorem allOnes_mass (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    (iidBits p hp hq J).mass (fun _=>1)=p^Fintype.card J := by simp [iidBits,bitMass]

end
end VertexMinor.FreshEdges
