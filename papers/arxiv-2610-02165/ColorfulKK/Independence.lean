import ColorfulKK.EntropyInput
import ColorfulKK.EntropyVariation

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {A V : Type*} [Fintype A] [Fintype V]

theorem independent_deficit (R : Law (A×V)) (P : Law A) (Q : Law V)
    (old : push R Prod.fst=P) (marg : push R Prod.snd=Q) {ε : ℝ} (gap : nats P+nats Q-nats R≤ε) :
    tv R (joint P (fun _=>Q))≤sqrt (ε/2) := by
  let t : A→Unit := fun _=>()
  let K : Unit→Law V := fun _=>Q
  apply corollary6_10 R P t K old
  · let proj (v : V) : Unit×V := ((),v)
    have eq := congrArg (fun L=>push L proj) marg
    rw [push_comp] at eq
    refine eq.trans ?_
    apply Law.ext_mass; rintro ⟨⟨⟩,v⟩
    simp only [push_mass,proj,Prod.mk.injEq,true_and,joint,t,K]
    rw [sum_eq_single v]
    · simp [P.total]
    · intro w _ ne; simp [ne]
    · simp
  · change nats (joint P (fun _=>Q))-_≤_
    simpa only [joint_entropy,←sum_mul,P.total,one_mul] using gap

namespace Triangle
variable {r : ℕ} [DecidableEq V] (G : Graph V r) (P : Law (Ω G))

def freshIndependent := joint P (fun _=>push P (G.vertex 0))
def freshAtVertex := resample P (G.vertex 0) (G.vertex 1)

theorem full_close (hr : 3≤r) (sym : G.Symmetric P) :
    tv (fullMix G P) (freshIndependent G P)≤sqrt (slack G P/2) := by
  apply independent_deficit
  · exact common_marginal (fullWeights G P) _ _ _ (extension_old G P)
  · exact common_marginal (fullWeights G P) _ _ _ (extension_vertex G sym)
  · have low := (lemma6_5ab G P hr sym).1
    unfold h1 at low; linarith

theorem tail_close (hr : 3≤r) (sym : G.Symmetric P) :
    tv (tailMix G P) (freshAtVertex G P)≤sqrt (slack G P/2) := by
  let X := G.vertex (d:=3) 0
  let Y := G.vertex (d:=3) 1
  let K := rowLaw P X Y
  have old : push (tailMix G P) Prod.fst=P :=
    common_marginal (tailWeights G P) _ _ _ (fun i=>extension_old G P (Fin.succ i))
  have pair := common_marginal (tailWeights G P) (tailExtension G P) _ _ (tail_pair G P sym)
  apply corollary6_10 (tailMix G P) P X K old
  · exact pair.trans ((resample_pair P X Y).symm.trans (joint_observe P X K))
  · change nats (resample P X Y)-_≤_
    rw [resample_entropy]
    have low := (lemma6_5ab G P hr sym).2
    change _≤_ at low
    change nats P+h2 G P-_≤_
    linarith

end Triangle
end
end ColorfulKK
