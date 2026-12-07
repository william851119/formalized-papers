import ConvexHoles.CriticalSectorIsolation
import ConvexHoles.CriticalWedgeTotals

namespace ConvexHoles.CriticalSector
open Finset Set
open scoped Classical
noncomputable section
variable {A B : Finset (Space 2)} {c : Space 2}

theorem fan_triple_isolation (five : FiniteWedgeBound 6 5 false false)
    (four : FiniteWedgeBound 6 4 true true) (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun p : Space 2=>p 0) (B:Set _))
    (none : ¬(dividedHoles A B).Nonempty) (three : ThreeWindowBound A B c)
    (size : 7≤A.card) (F : FanOrder A B c) :
    TripleIsolation (fun i=>(wedgeOccupants A B c i).card) ((forwardRays A c).card+1) := by
  obtain ⟨G⟩ := fan_label F
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  intro i j _ _ wi ij lo hi
  change (wedgeOccupants A B c i).card=3 at wi
  change (wedgeOccupants A B c j).card=0
  by_contra! bad
  obtain ⟨q,qj⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨p,pi⟩ := card_pos.mp (show 0<(wedgeOccupants A B c i).card by omega)
  obtain ⟨pb,pidx⟩ := mem_filter.mp pi
  obtain ⟨qb,qidx⟩ := mem_filter.mp qj
  have gap := F.rank_gap gp ca sep pb qb
  rw [pidx,qidx] at gap
  obtain ⟨k,eq,idx⟩ := gap
  have fits := fit_window (d:=4) (n:=(A.erase c).card)
    (by rw [card_erase_of_mem ca]; omega) (by decide) (G.rank_bounds ca dis pb) (G.rank_bounds ca dis qb)
    (by omega)
  obtain ⟨s,sn,proper,r,t⟩ := fits
  exact G.exclude_window five four gp ca sep inj none three pi qb (qidx ▸ ij.symm) wi.ge
    (Or.inr rfl) sn proper r t

/-- With six points on the left there are four possibly occupied sectors.
If one has a triple, Lemma 18(i) confines every point outside it to the
single opposite end of the fan. -/
theorem fan_six_concentrated (five : FiniteWedgeBound 6 5 false false)
    (four : FiniteWedgeBound 6 4 true true) (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun p : Space 2=>p 0) (B:Set _))
    (none : ¬(dividedHoles A B).Nonempty) (three : ThreeWindowBound A B c)
    (size : A.card=6) (F : FanOrder A B c) :
    ∀i,i≤(forwardRays A c).card → (wedgeOccupants A B c i).card=3 →
      ∃j,∀k,k≠i → (wedgeOccupants A B c k).Nonempty → k=j := by
  obtain ⟨G⟩ := fan_label F
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have fiveRays : (A.erase c).card=5 := by rw [card_erase_of_mem ca,size]
  intro i _ wi
  obtain ⟨p,pi⟩ := card_pos.mp (show 0<(wedgeOccupants A B c i).card by omega)
  have pb := (mem_filter.mp pi).1
  have distant (q) (qb : q∈B) (other : wedgeIndex A c q≠i) :
      (F.rank p=1 ∧ F.rank q=4) ∨ (F.rank p=4 ∧ F.rank q=1) := by
    have pr := G.rank_bounds ca dis pb
    have qr := G.rank_bounds ca dis qb
    rw [fiveRays] at pr qr
    by_contra missing
    have gap : F.rank p<F.rank q+3 ∧ F.rank q<F.rank p+3 := by omega
    obtain ⟨s,sn,proper,r,t⟩ := fit_window (n:=5) (d:=3) (by decide) (by decide) pr qr gap
    rw [←fiveRays] at sn proper
    exact G.exclude_window five four gp ca sep inj none three pi qb other wi.ge (Or.inl rfl) sn proper r t
  by_cases all_ : ∀q∈B,wedgeIndex A c q=i
  · exact ⟨i,fun k _ ⟨q,qk⟩=>(mem_filter.mp qk).2.symm.trans (all_ q (mem_filter.mp qk).1)⟩
  push_neg at all_
  obtain ⟨q,qb,qi⟩ := all_
  refine ⟨wedgeIndex A c q,?_⟩
  intro k ki hk
  obtain ⟨z,zk⟩ := hk
  obtain ⟨zb,zi⟩ := mem_filter.mp zk
  have a := distant q qb qi
  have b := distant z zb (zi ▸ ki)
  obtain ⟨n,rank,idx⟩ := F.rank_gap gp ca sep zb qb
  rw [zi] at idx
  omega

end
end ConvexHoles.CriticalSector
