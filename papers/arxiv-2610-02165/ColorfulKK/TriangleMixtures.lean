import ColorfulKK.TriangleExtensions
import ColorfulKK.ExtensionMixture
import ColorfulKK.ColorInformation

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

def fullWeights := (extension_gain P (extension G P) (by decide : 0<1) (claim4_1 G P)).choose
def fullMix := mixture (fullWeights G P) (extension G P)
def tailExtension (i : Fin 2) := extension G P i.succ

theorem tail_disjoint : overlapAtMost 1 (tailExtension G P) := by
  rintro ⟨a,v⟩
  apply card_le_one.mpr
  intro i hi j hj
  exact Fin.succ_injective _ (candidate_unique G _ _ a v (extension_candidate G P _ _ _ (mem_filter.mp hi).2)
    (extension_candidate G P _ _ _ (mem_filter.mp hj).2))

def tailWeights := (extension_gain P (tailExtension G P) (by decide : 0<1) (tail_disjoint G P)).choose
def tailMix := mixture (tailWeights G P) (tailExtension G P)

theorem full_weights (i : Fin 3) :
    (fullWeights G P).mass i=exp (nats (extension G P i))/∑j,exp (nats (extension G P j)) :=
  (extension_gain P _ (by decide : 0<1) (claim4_1 G P)).choose_spec.1 i

theorem tail_pair (sym : G.Symmetric P) (i : Fin 2) :
    push (tailExtension G P i) (fun z=>(G.vertex 0 z.1,z.2))=push P (G.pair 0 1) := by
  let f (z : ((V×V)×(Option (Fin r)×Option (Fin r)))×V) := (z.1.1.1,z.2)
  have eq := congrArg (fun L=>push L f) (resample_pair P (look G i.succ) (G.vertex i.succ))
  rw [push_comp,push_comp] at eq
  have obs (a : Ω G) : (rest G i.succ a).1=G.vertex 0 a := by fin_cases i <;> rfl
  have changeView : f ∘ (fun (z : Ω G×V)=>(look G i.succ z.1,z.2))=
      (fun z=>(G.vertex 0 z.1,z.2)) := funext (fun z=>Prod.ext (obs z.1) rfl)
  have changePair : f ∘ (fun a=>(look G i.succ a,G.vertex i.succ a))=G.pair 0 i.succ :=
    funext (fun a=>Prod.ext (obs a) rfl)
  rw [changeView,changePair] at eq
  exact eq.trans (G.pair_symmetric sym (Fin.succ_ne_zero i).symm (by decide))

theorem full_mix_bound (sym : G.Symmetric P) : nats (fullMix G P)-nats P≤h1 G P :=
  mixture_unconditioned P _ (extension_old G P) _ (extension_vertex G sym) _

theorem tail_mix_bound (sym : G.Symmetric P) : nats (tailMix G P)-nats P≤h2 G P :=
  mixture_conditioned P (tailExtension G P) (fun i=>extension_old G P i.succ) (G.vertex 0)
    (push P (G.pair 0 1)) (tail_pair G P sym) _

theorem extension_power (sym : G.Symmetric P) (i : Fin 3) :
    exp (nats (extension G P i)-nats P)=exp (h3 G P)/exp (colorInfo G P i) := by
  rw [extension_entropy G sym,show nats P+h3 G P-colorInfo G P i-nats P=h3 G P-colorInfo G P i by ring,
    exp_sub]

theorem full_mix_power (sym : G.Symmetric P) :
    exp (nats (fullMix G P)-nats P)=exp (h3 G P)*
      (1+1/exp (colorInfo G P 1)+1/exp (colorInfo G P 0)) := by
  have eq := (extension_gain P _ (by decide : 0<1) (claim4_1 G P)).choose_spec.2.2 rfl
  change (∑i,exp (nats (extension G P i)-nats P))=exp (nats (fullMix G P)-nats P) at eq
  rw [←eq,Fin.sum_univ_three]
  simp only [extension_power G P sym,colorInfo_zero,exp_zero,div_one]
  ring

theorem tail_mix_power (sym : G.Symmetric P) :
    exp (nats (tailMix G P)-nats P)=exp (h3 G P)*(1+1/exp (colorInfo G P 1)) := by
  have eq := (extension_gain P _ (by decide : 0<1) (tail_disjoint G P)).choose_spec.2.2 rfl
  change (∑i,exp (nats (tailExtension G P i)-nats P))=exp (nats (tailMix G P)-nats P) at eq
  rw [←eq,Fin.sum_univ_two]
  change exp (nats (extension G P 1)-nats P)+exp (nats (extension G P 2)-nats P)=_
  simp only [extension_power G P sym,colorInfo_zero,exp_zero,div_one]
  ring

end
end ColorfulKK.Triangle
