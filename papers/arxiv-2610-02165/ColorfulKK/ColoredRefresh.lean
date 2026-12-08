import ColorfulKK.StabilityPairs

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

def colorBase (a : Ω G) := (G.vertex 0 a,G.edgeColor 0 1 a)
def sampledColor := resample P (colorBase G) (G.vertex 1)

theorem color_pair :
    push (extension G P 1) (view (colorBase G))=push P (fun a=>(colorBase G a,G.vertex 1 a)) := by
  let f (z : Refined V r×V) := ((z.1.1.1,z.1.2.1),z.2)
  have h := congrArg (fun M=>push M f) (resample_pair P (look G 1) (G.vertex 1))
  rw [push_comp,push_comp] at h; exact h

theorem lemma6_31 (hr : 3≤r) (sym : G.Symmetric P) :
    tv (extension G P 1) (sampledColor G P)≤sqrt (((4*((r:ℝ)-1)+1)*slack G P)/2) := by
  let t := colorBase G
  let K := rowLaw P t (G.vertex 1)
  apply corollary6_10 (extension G P 1) P t K (extension_old G P 1)
  · exact (color_pair G P).trans ((resample_pair P t (G.vertex 1)).symm.trans (joint_observe P t K))
  · have lo := (lemma6_5fg G P hr sym).2
    change nats (resample P t (G.vertex 1))-_≤_
    rw [resample_entropy]
    change given P (G.vertex 1) t-_≤_ at lo
    linarith

end
end ColorfulKK.Triangle
