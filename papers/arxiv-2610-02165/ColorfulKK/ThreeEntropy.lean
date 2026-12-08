import ColorfulKK.ThreeSupports
import ColorfulKK.EdgeCounts
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section

theorem disjoint_mix_entropy {I X : Type*} [Fintype I] [Fintype X]
    (w : Law I) (L : I→Law X) (disj : overlapAtMost 1 L) :
    nats (mixture w L)=nats w+∑i,w.mass i*nats (L i) := by
  let J := joint w L
  have h := given_le_log_fiber_size J Prod.snd Prod.fst
    (fun x=>univ.filter (fun i=>0<(L i).mass x)) 1
    (fun z hz=>mem_filter.mpr ⟨mem_univ _,pos_of_mul_pos_right hz (w.nonneg _)⟩) (fun z _=>disj z.2)
  have e := le_antisymm (show given J Prod.fst Prod.snd≤0 by simpa using h) (given_nonneg ..)
  change nats (push J Prod.swap)-nats (mixture w L)=0 at e
  rw [nats_push_inj _ _ Prod.swap_injective] at e
  rw [←joint_entropy]
  exact (sub_eq_zero.mp e).symm

namespace ThreeColors
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V 3)

private theorem conclude (P : Law (Ω G)) (le : 2*Triangle.h3 G P+log 3≤nats (push P (G.pair 0 1))) :
    2*nats P≤3*nats (push P (G.pair 0 1))-log 3 := by
  rw [Triangle.h3,Triangle.given_rest] at le
  change 2*(nats P-nats (push P (G.pair 0 1)))+_≤_ at le
  linarith

/-- The uniform index and independent fair swap from the initial proof of
Theorem 3.1. All six choices are recovered from the resulting quintuple. -/
theorem uniform_choice_bound (P : Law (Ω G)) (sym : G.Symmetric P) :
    2*nats P≤3*nats (push P (G.pair 0 1))-log 3 := by
  let w : Law (Fin 3×Bool) := uniform univ univ_nonempty
  have wmass (s : Fin 3×Bool) : w.mass s=1/6 := by simp [w,Fintype.card_prod]
  have wn : nats w=log 6 := by simp only [nats,wmass,term]; norm_num [log_div,Fintype.card_prod]; ring
  have ave : nats P+2*Triangle.h3 G P-log 2≤∑s,w.mass s*nats (output G P s) := by
    calc
      _ = ∑s,w.mass s*(nats P+2*Triangle.h3 G P-log 2) := by rw [←sum_mul,w.total,one_mul]
      _ ≤ _ := sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (output_entropy G P sym s) (w.nonneg s))
  have ub := mixture_unconditioned P (output G P) (output_old G P) _ (output_pair G P sym) w
  rw [disjoint_mix_entropy w _ (claim3_2 G P),wn] at ub
  have log6 : log 6=log 3+log 2 := by rw [←log_mul (by norm_num) (by norm_num)]; norm_num
  apply conclude
  linarith

theorem theorem3_5_nats (P : Law (Ω G)) (sym : G.Symmetric P) :
    2*nats P≤3*nats (push P (G.pair 0 1))-log 3 := by
  obtain ⟨w,_,_,eq⟩ := extension_gain P (output G P) (by decide : 0<1) (claim3_2 G P)
  have ub := mixture_unconditioned P (output G P) (output_old G P) _ (output_pair G P sym) w
  have powers : 6*exp (2*Triangle.h3 G P-log 2)≤exp (nats (push P (G.pair 0 1))) := by
    calc
      _ = ∑_s : Fin 3×Bool, exp (2*Triangle.h3 G P-log 2) := by simp [Fintype.card_prod]
      _ ≤ ∑s,exp (nats (output G P s)-nats P) := sum_le_sum (fun s _=>exp_le_exp.mpr (by linarith [output_entropy G P sym s]))
      _ = _ := eq rfl
      _ ≤ _ := exp_le_exp.mpr ub
  rw [exp_sub,exp_log (by norm_num)] at powers
  apply conclude
  apply exp_le_exp.mp
  rw [exp_add,exp_log (by norm_num)]
  linarith

theorem theorem3_5 (P : Law (Ω G)) (sym : G.Symmetric P) :
    2*bits P≤3*bits (push P (G.pair 0 1))-logb 2 3 := by
  have le := div_le_div_of_nonneg_right (theorem3_5_nats G P sym) (log_pos (by norm_num : (1:ℝ)<2)).le
  simpa only [bits,logb,sub_div,mul_div_assoc] using le

end ThreeColors
end
end ColorfulKK
