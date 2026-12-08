import NearlyEven.Basic
import EvenDegeneracy.Stars.TotalObservation

namespace NearlyEven
open Finset EvenDegeneracy EvenDegeneracy.Random EvenDegeneracy.Stars
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem induced_parity [LinearOrder V] (G : SimpleGraph V) (S : Finset V) :
    parity (encode G) (internal S)=((G.induce (S:Set V)).edgeFinset.card:Bit) := by
  rw [parity_internal_card,decodeInside_eq,show decode (encode G)=G from (edgeCoordinates V).right_inv G]
  congr! 4

theorem edgeParity_step (G : SimpleGraph V) {S : Finset V} {v : V} (mem : v∈S) :
    ((G.induce (S:Set V)).edgeFinset.card:Bit)=
      ((G.induce ((S.erase v):Set V)).edgeFinset.card:Bit)+∑w∈S.erase v,edgeBit G w v := by
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have sumEq :
      (∑w∈S,edgeBit G v w) = ∑w∈S.erase v,edgeBit G w v := calc
    (∑w∈S,edgeBit G v w) = ∑w∈S.erase v,edgeBit G v w := by
      simpa only [edgeBit_self,add_zero] using (sum_erase_add S (edgeBit G v) mem).symm
    _ = _ := sum_congr rfl (fun w _=>edgeBit_comm ..)
  rw [←induced_parity,←induced_parity,Side.internal_step mem (encode G),parity_star_degree,
    show decode (encode G)=G from (edgeCoordinates V).right_inv G,←sum_edges,sumEq,add_comm]
  congr!

theorem stateParity_delete (G : SimpleGraph V) {S : Finset V} (labels : V→Bit)
    {v : V} (mem : v∈S) :
    stateParity G S labels=labels v+stateParity G (S.erase v) (flip G labels v) := by
  unfold stateParity flip
  rw [edgeParity_step G mem,←sum_erase_add S labels mem,sum_add_distrib]
  ac_rfl

theorem stateParity_step (G : SimpleGraph V) {S : Finset V} {labels : V→Bit}
    {v : V} (mem : v∈S) (legal : labels v=0) :
    stateParity G S labels=stateParity G (S.erase v) (flip G labels v) := by
  simpa only [legal,zero_add] using stateParity_delete G labels mem

theorem Run.parity {G : SimpleGraph V} {S labels T final} (run : Run G S labels T final) :
    stateParity G S labels=stateParity G T final := by
  induction run with
  | refl => rfl
  | step v mem legal _ ih => exact (stateParity_step G mem legal).trans ih

omit [Fintype V] [DecidableEq V] in
@[simp] theorem stateParity_empty (G : SimpleGraph V) (labels : V→Bit) : stateParity G ∅ labels=0 := by
  have empty : (G.induce ((∅:Finset V):Set V)).edgeFinset=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => exact False.elim (notMem_empty _ x.prop)
  simp [stateParity,empty]

theorem Good.parity {G : SimpleGraph V} {S labels} (h : Good G S labels) : stateParity G S labels=0 := by
  obtain ⟨_,run⟩ := h
  simpa only [stateParity_empty] using run.parity

end
end NearlyEven
