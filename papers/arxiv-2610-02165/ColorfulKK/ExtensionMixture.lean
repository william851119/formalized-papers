import ColorfulKK.Mixture
import Mathlib.Algebra.BigOperators.Field

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {I Ω T V : Type*} [Fintype I] [Nonempty I] [Fintype Ω] [Fintype T] [Fintype V]

/-- The old sample has the same law in all extensions, so removing its
entropy scales every summand by the same factor. -/
theorem extension_gain (P : Law Ω) (L : I→Law (Ω×V)) {s : ℕ} (hs : 0<s) (cap : overlapAtMost s L) :
    ∃w : Law I, (∀i,w.mass i=exp (nats (L i))/∑j,exp (nats (L j))) ∧
      (∑i,exp (nats (L i)-nats P))≤s*exp (nats (mixture w L)-nats P) ∧
      (s=1 → (∑i,exp (nats (L i)-nats P))=exp (nats (mixture w L)-nats P)) := by
  obtain ⟨w,weights,le,eq⟩ := lemma3_4 L hs cap
  refine ⟨w,weights,?_,?_⟩
  · simpa only [exp_sub,←sum_div,mul_div_assoc] using div_le_div_of_nonneg_right le (exp_pos (nats P)).le
  · intro one
    simpa only [exp_sub,←sum_div] using congrArg (·/exp (nats P)) (eq one)

omit [Nonempty I] in
theorem mixture_unconditioned (P : Law Ω) (L : I→Law (Ω×V)) (old : ∀i,push (L i) Prod.fst=P)
    (Q : Law V) (common : ∀i,push (L i) Prod.snd=Q) (w : Law I) :
    nats (mixture w L)-nats P≤nats Q := by
  have le := KKEntropy.joint_subadditive (mixture w L)
  rw [common_marginal w L _ _ old,common_marginal w L _ _ common] at le
  linarith

omit [Nonempty I] in
theorem mixture_conditioned (P : Law Ω) (L : I→Law (Ω×V)) (old : ∀i,push (L i) Prod.fst=P)
    (view : Ω→T) (Q : Law (T×V)) (common : ∀i,push (L i) (fun z=>(view z.1,z.2))=Q)
    (w : Law I) : nats (mixture w L)-nats P≤nats Q-nats (push P view) := by
  let M := mixture w L
  have orig : push M Prod.fst=P := common_marginal w L _ _ old
  have pair : push M (fun z=>(view z.1,z.2))=Q := common_marginal w L _ _ common
  have base : push M (fun z=>view z.1)=push P view := by rw [←orig,push_comp]; rfl
  have le := KKEntropy.given_finer M Prod.snd (fun z=>view z.1) Prod.fst
    (fun a b e=>congrArg view e)
  have jointEq : nats (push M (fun z=>(z.1,z.2)))=nats M := nats_push_inj _ _ Function.injective_id
  simpa only [given,jointEq,orig,pair,base] using le

end
end ColorfulKK
