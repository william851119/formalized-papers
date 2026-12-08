import ColorfulKK.Basic
import CliquePowers.EntropyConditionalLaw

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty I]

/-- Lemma 3.4. The entropy-maximizing choice of index has mass proportional
to the component entropy power. For disjoint supports equality holds. -/
theorem lemma3_4 (L : I→Law X) {s : ℕ} (hs : 0<s) (cap : overlapAtMost s L) :
    ∃w : Law I, (∀i,w.mass i=exp (nats (L i))/∑j,exp (nats (L j))) ∧
      (∑i,exp (nats (L i)))≤s*exp (nats (mixture w L)) ∧
      (s=1 → (∑i,exp (nats (L i)))=exp (nats (mixture w L))) := by
  obtain ⟨w,proportional,le⟩ := lemma3_9 hs L cap
  refine ⟨w,proportional,le,?_⟩
  rintro rfl
  have lower : ∑i,exp (nats (L i))≤exp (nats (mixture w L)) := by simpa using le
  apply le_antisymm lower
  let Z := ∑i,exp (nats (L i))
  have pos : 0<Z := sum_pos (fun _ _=>exp_pos _) univ_nonempty
  have each (i : I) : term (w.mass i)+w.mass i*nats (L i)=w.mass i*log Z := by
    have h : log (w.mass i)=nats (L i)-log Z := by
      rw [proportional,log_div (exp_pos _).ne' pos.ne',log_exp]
    rw [term,h]; ring
  have jointEq : nats (joint w L)=log Z := by
    rw [joint_entropy,nats,←sum_add_distrib]
    simp only [each,←sum_mul,w.total,one_mul]
  have capE := given_nonneg (joint w L) Prod.fst Prod.snd
  change 0≤nats (push (joint w L) Prod.swap)-nats (mixture w L) at capE
  rw [nats_push_inj _ _ Prod.swap_injective,jointEq] at capE
  exact (exp_le_exp.mpr (sub_nonneg.mp capE)).trans_eq (exp_log pos)

theorem lemma3_4_bits (L : I→Law X) {s : ℕ} (hs : 0<s) (cap : overlapAtMost s L) :
    ∃w : Law I,(∑i,(2:ℝ)^bits (L i))≤s*(2:ℝ)^bits (mixture w L) ∧
      (s=1 → (∑i,(2:ℝ)^bits (L i))=(2:ℝ)^bits (mixture w L)) := by
  obtain ⟨w,_,le,eq⟩ := lemma3_4 L hs cap
  exact ⟨w,by simpa only [bits,two_rpow_bits] using le,
    fun one=>by simpa only [bits,two_rpow_bits] using eq one⟩

end
end ColorfulKK
