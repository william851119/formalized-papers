import EntropyTuran.Tents.Gluing
import KKEntropy.Preliminaries

namespace EdgeInducibility.Cycle
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {ι Ω X T : Type*} [Fintype ι] [Fintype Ω] [Fintype X] [Fintype T]

/-- The mixture bound for equipotent entropy powers on disjoint supports. -/
theorem disjoint_gain [Nonempty ι] (S : ι → Law Ω) (h : ℝ) (entropy : ∀i,nats (S i)=h)
    (separate : ∀i j a, 0<(S i).mass a → 0<(S j).mass a → i=j) :
    ∃ w : Law ι, log (Fintype.card ι)+h ≤ nats (mixture w S) := by
  have dis : overlapAtMost 1 S := by
    intro a
    apply card_le_one.mpr
    intro i hi j hj
    exact separate i j a (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨w,_,b⟩ := lemma3_9 (by decide : 0<1) S dis
  refine ⟨w,exp_le_exp.mp ?_⟩
  rw [exp_add,exp_log (Nat.cast_pos.mpr Fintype.card_pos)]
  simpa [entropy] using b

/-- The conditional-resampling bound in Claim 5.4.  Each conditional sample
preserves its local joint law and is independent of the rest given that law's
conditioning coordinates. The possible extensions distinguish their indices. -/
theorem resample_bound [Nonempty ι] (P : Law Ω) (look : ι → Ω → T) (val : ι → Ω → X)
    (Q : Law X) (common : ∀i,push P (val i)=Q)
    (h : ℝ) (entropy : ∀i,given P (val i) (look i)=h)
    (separate : ∀ i j a b c, look i a=look i b → look j a=look j c → val i b=val j c → i=j) :
    log (Fintype.card ι)+h ≤ nats Q := by
  let J (i : ι) := push P (fun a => (look i a,val i a))
  have marg (i : ι) : push P (look i)=push (J i) Prod.fst := by
    dsimp only [J]
    rw [push_comp]; rfl
  choose R old joint ent using fun i => EntropyTuran.Tents.glue P (look i) (J i) (marg i)
  have valMarg (i : ι) : push (R i) Prod.snd=Q := by
    have eq := congrArg (fun L => push L Prod.snd) (joint i)
    simp only [push_comp,J] at eq
    exact eq.trans (common i)
  have realizer (i : ι) (a : Ω) (x : X) (pos : 0<(R i).mass (a,x)) :
      ∃ b, look i a=look i b ∧ val i b=x := by
    have pr := push_mass_pos_of (R i) (fun z => (look i z.1,z.2)) pos
    rw [joint i] at pr
    obtain ⟨b,eq,_⟩ := (push_mass_pos_iff ..).mp pr
    exact ⟨b,(congrArg Prod.fst eq).symm,congrArg Prod.snd eq⟩
  have ent' (i : ι) : nats (R i)=nats P+h := by
    have eq := entropy i
    change nats (J i)-nats (push P (look i))=h at eq
    linarith [ent i]
  obtain ⟨w,cap⟩ := disjoint_gain R _ ent' (by
    rintro i j ⟨a,x⟩ hi hj
    obtain ⟨b,tb,vb⟩ := realizer i a x hi
    obtain ⟨c,tc,vc⟩ := realizer j a x hj
    exact separate i j a b c tb tc (vb.trans vc.symm))
  have upper := KKEntropy.joint_subadditive (mixture w R)
  rw [common_marginal w R _ _ old,common_marginal w R _ _ valMarg] at upper
  linarith

end
end EdgeInducibility.Cycle
