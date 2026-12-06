import GLS.Fibers
import GLS.Labels
import GLS.Incidences

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def tuplesOn (t : ℕ) (family : V → Finset (Finset V)) (H : Finset V) : Finset (V × (Fin t ↪ V)) :=
  (labelledTuples t family).filter fun z ↦ insert z.1 (tupleLeaves z.2)=H

private theorem tuplesOn_card (t : ℕ) (family : V → Finset (Finset V)) (centers : Finset V → Finset V)
    (sub : ∀ H, centers H ⊆ H)
    (leaves : ∀ v S, S ∈ family v ↔ v∉S ∧ S.card=t ∧ v∈centers (insert v S))
    (H : Finset V) (size : H.card=t+1) :
    (tuplesOn t family H).card=t.factorial*(centers H).card := by
  classical
  let localFamily (v : V) : Finset (Finset V) := if v∈centers H then {H.erase v} else ∅
  have he (v : V) (hv : v∈centers H) : (H.erase v).card=t := by
    rw [card_erase_of_mem (sub H hv),size]
    omega
  have eq : tuplesOn t family H = labelledTuples t localFamily := by
    ext z
    obtain ⟨v,f⟩:=z
    simp only [tuplesOn,labelledTuples,mem_filter,mem_univ,true_and,leaves]
    constructor
    · rintro ⟨⟨nv,sz,cen⟩,ident⟩
      rw [ident] at cen
      have erase := congrArg (fun B : Finset V ↦ B.erase v) ident
      simpa [localFamily,cen,erase_insert nv] using erase
    · intro mem
      by_cases hv : v∈centers H
      · have eq : tupleLeaves f=H.erase v := by simpa [localFamily,hv] using mem
        rw [eq,insert_erase (sub H hv)]
        exact ⟨⟨notMem_erase _ _,he v hv,hv⟩,rfl⟩
      · simp [localFamily,hv] at mem
  rw [eq,labelled_tuples_card]
  · apply congrArg (t.factorial * ·)
    simp [localFamily,apply_ite Finset.card]
  · intro v S hS
    by_cases hv : v∈centers H
    · obtain rfl : S=H.erase v := by simpa [localFamily,hv] using hS
      exact he v hv
    · simp [localFamily,hv] at hS

/-- Ordered-tuple counts on a fixed support in all three cases of equation (4). -/
theorem labelled_support_cases (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u : V} (hu : u∉S) (hc : G.IsClique S)
    (ht : 3≤S.card) (connected : ∃ x∈S,G.Adj u x) :
    let H:=insert u S
    let t:=S.card
    let k:=(S.filter (G.Adj u)).card
    let P:=(tuplesOn t (phiGoodLeaves G t) H).card
    let O:=(tuplesOn t (omegaLeaves G t) H).card
    (k+2≤t → P=t.factorial ∧ O=k*t.factorial) ∧
    (k+1=t → P=2*t.factorial ∧ O=(t-1)*t.factorial) ∧
    (k=t → P=(t+1).factorial ∧ O=(t+1).factorial) := by
  classical
  have sz : (insert u S).card=S.card+1 := card_insert_of_notMem hu
  have p := tuplesOn_card S.card (phiGoodLeaves G S.card) (phiCenters G)
    (fun H ↦ filter_subset ..) (phi_leaf_iff G (by omega)) (insert u S) sz
  have o := tuplesOn_card S.card (omegaLeaves G S.card) (omegaCenters G)
    (fun H ↦ filter_subset ..) (omega_leaf_iff G S.card) (insert u S) sz
  obtain ⟨small,middle,full⟩ := support_cases (G:=G) hu hc ht connected
  dsimp only at *
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩
  · obtain ⟨hp,ho⟩ := small h
    rw [p,o,hp,ho,Nat.mul_one,Nat.mul_comm]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hp,ho⟩ := middle h
    have k : (S.filter (G.Adj u)).card = S.card-1 := by omega
    rw [p,o,hp,ho,k,Nat.mul_comm S.card.factorial 2,Nat.mul_comm S.card.factorial (S.card-1)]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hp,ho⟩ := full h
    rw [p,o,hp,ho,Nat.factorial_succ,Nat.mul_comm]
    exact ⟨rfl,rfl⟩

end
end GLS
