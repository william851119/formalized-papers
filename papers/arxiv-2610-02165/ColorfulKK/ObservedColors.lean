import ColorfulKK.Observation
import ColorfulKK.TriangleMixtures
import ColorfulKK.ColorMix

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Real Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

def freshOne (z : Ω G×V) := G.color (G.vertex 2 z.1) z.2
def freshTwo (z : Ω G×V) := (G.color (G.vertex 0 z.1) z.2,G.color (G.vertex 1 z.1) z.2)

private theorem permute_entropy (sym : G.Symmetric P) (i : Fin 3) :
    nats (push P (look G 0 ∘ Ordered.reindex (Equiv.swap 0 i)))=nats (push P (look G 0)) := by
  rw [←push_comp,sym]

omit [DecidableEq V] in
private theorem ap1 (x : Ω G) :
    (look G 0 ∘ Ordered.reindex (Equiv.swap 0 1)) x=
      (G.pair 0 2 x,(G.edgeColor 0 1 x,G.edgeColor 2 1 x)) := by
  simp only [Function.comp_apply,look,rest,labels,Matrix.cons_val_zero,Graph.pair,Graph.edgeColor,
    Graph.vertex,Ordered.reindex_tuple]
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]
  simp [G.symm (Ordered.tuple x 1)]
omit [DecidableEq V] in
private theorem ap2 (x : Ω G) :
    (look G 0 ∘ Ordered.reindex (Equiv.swap 0 2)) x=
      ((G.vertex 1 x,G.vertex 0 x),(G.edgeColor 1 2 x,G.edgeColor 0 2 x)) := by
  simp only [Function.comp_apply,look,rest,labels,Matrix.cons_val_zero,Graph.pair,Graph.edgeColor,
    Graph.vertex,Ordered.reindex_tuple]
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by decide : (1:Fin 3)≠0) (by decide : (1:Fin 3)≠2)]
  simp [G.symm (Ordered.tuple x 2)]

private theorem rest_eq (sym : G.Symmetric P) (i : Fin 3) :
    nats (push P (rest G i))=nats (push P (rest G 0)) := by
  have eq := congrArg (fun z=>nats P-z) ((given_rest_eq G sym i).trans (given_rest_eq G sym 0).symm)
  simpa only [given_rest,sub_sub_cancel] using eq

theorem freshOne_entropy (sym : G.Symmetric P) :
    given (extension G P 1) (freshOne G) Prod.fst=colorInfo G P 0-colorInfo G P 1 := by
  let f (t : (V×V)×(Option (Fin r)×Option (Fin r))) (v : V) := G.color t.1.2 v
  have obs := observe_resample P (look G 1) (G.vertex 1) f
  change given (extension G P 1) (freshOne G) Prod.fst=given P (G.edgeColor 2 1) (look G 1) at obs
  rw [obs,given,colorInfo,colorInfo,given,given]
  have eq := nats_fibers P (fun a=>(look G 1 a,G.edgeColor 2 1 a)) (look G 0 ∘ Ordered.reindex (Equiv.swap 0 1)) (by
    intro a b
    rw [ap1,ap1]
    simp [Prod.mk.injEq,look,rest,labels]; tauto)
  rw [eq,permute_entropy G P sym,rest_eq G P sym 1]
  change nats (push P (look G 0))-nats (push P (look G 1)) =
    (nats (push P (look G 0))-nats (push P (rest G 0)))-(nats (push P (look G 1))-nats (push P (rest G 0)))
  ring

theorem freshTwo_entropy (sym : G.Symmetric P) :
    given (extension G P 2) (freshTwo G) Prod.fst=colorInfo G P 0 := by
  let f (t : (V×V)×(Option (Fin r)×Option (Fin r))) (v : V) := (G.color t.1.1 v,G.color t.1.2 v)
  have obs := observe_resample P (look G 2) (G.vertex 2) f
  change given (extension G P 2) (freshTwo G) Prod.fst=given P (fun a=>(G.edgeColor 0 2 a,G.edgeColor 1 2 a)) (look G 2) at obs
  rw [obs,given,colorInfo,given]
  have eq := nats_fibers P (fun a=>(look G 2 a,(G.edgeColor 0 2 a,G.edgeColor 1 2 a)))
    (look G 0 ∘ Ordered.reindex (Equiv.swap 0 2)) (by
    intro a b; rw [ap2,ap2]; simp [look,rest,labels,Graph.pair,Prod.mk.injEq]; tauto)
  rw [eq,permute_entropy G P sym]
  have base := colorInfo_zero G P
  change nats (push P (look G 2))-nats (push P (rest G 2))=0 at base
  rw [rest_eq G P sym 2] at base
  change nats (push P (look G 0))-nats (push P (look G 2))=nats (push P (look G 0))-nats (push P (rest G 0))
  linarith

theorem graph_color_power (sym : G.Symmetric P) :
    log (exp (colorInfo G P 1)+1)≤given P (G.edgeColor 0 1) (G.vertex 0) := by
  let X := G.vertex (d:=3) 0
  let A := G.edgeColor (k:=3) 0 1
  let B := G.edgeColor (k:=3) 0 2
  have same := congrArg (fun Q=>push Q (fun z=>(z.1,G.color z.1 z.2)))
    (G.pair_symmetric sym (by decide : (0:Fin 3)≠2) (by decide : (0:Fin 3)≠1))
  rw [push_comp,push_comp] at same
  have mix := distinct_color_power P X A B (fun a=>G.proper_at a (by decide) (by decide) (by decide)) same
  have le := KKEntropy.given_finer P A (fun x=>(X x,B x)) (rest G 1) (by
    intro a b eq
    have v₁ : X a=X b := congrArg Prod.fst eq
    have v₂ : B a=B b := congrArg (fun z : V×V=>G.color z.1 z.2) eq
    exact Prod.ext v₁ v₂)
  have eq := nats_fibers P (look G 1) (fun a=>(rest G 1 a,A a)) (by
    intro a b; simp [look,rest,labels,A,Prod.mk.injEq])
  have gained : colorInfo G P 1=given P A (rest G 1) := congrArg (fun v=>v-nats (push P (rest G 1))) eq
  exact (log_le_log (by positivity) (add_le_add_left (exp_le_exp.mpr (gained.le.trans le)) 1)).trans mix

end
end ColorfulKK.Triangle
