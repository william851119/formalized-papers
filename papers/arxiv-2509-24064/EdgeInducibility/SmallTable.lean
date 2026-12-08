import EdgeInducibility.SmallOrders
import EdgeInducibility.SmallFamilies
import EdgeInducibility.Paw
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace EdgeInducibility.SmallOrders
open SimpleGraph
noncomputable section

/-- The ten nonempty isomorphism types in Table 1. -/
inductive Listed {V : Type*} (G : SimpleGraph V) : Prop
  | edge (e : G ≃g completeGraph (Fin 2)) : Listed G
  | starTwo (e : G ≃g TwoParts.star 2) : Listed G
  | triangle (e : G ≃g completeGraph (Fin 3)) : Listed G
  | starThree (e : G ≃g TwoParts.star 3) : Listed G
  | square (e : G ≃g TwoParts.balanced false 2) : Listed G
  | diamond (e : G ≃g TwoParts.balanced true 2) : Listed G
  | matching (e : G ≃g matchingHost 2) : Listed G
  | cliqueFour (e : G ≃g completeGraph (Fin 4)) : Listed G
  | path (e : G ≃g pathGraph 4) : Listed G
  | paw (e : G ≃g Paw.graph) : Listed G

private def identify {n m : ℕ} {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : Fin n → W) (bij : Function.Bijective f)
    (adj : ∀ i j,H.Adj (f i) (f j) ↔ (pattern n m).Adj i j) : pattern n m ≃g H where
  toEquiv := Equiv.ofBijective f bij
  map_rel_iff' := adj _ _

private def edgeIso : pattern 2 1 ≃g completeGraph (Fin 2) := by
  apply identify _ id Function.bijective_id
  intro i j
  decide +revert

private def starTwoIso : pattern 3 3 ≃g TwoParts.star 2 := by
  apply identify _ ![Sum.inl 0,Sum.inr 0,Sum.inr 1] (by constructor <;> decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [TwoParts.graph] <;> decide

private def triangleIso : pattern 3 7 ≃g completeGraph (Fin 3) := by
  apply identify _ id Function.bijective_id
  intro i j
  decide +revert

private def starThreeIso : pattern 4 11 ≃g TwoParts.star 3 := by
  apply identify _ ![Sum.inl 0,Sum.inr 0,Sum.inr 1,Sum.inr 2] (by constructor <;> decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [TwoParts.graph] <;> decide

private def squareIso : pattern 4 30 ≃g TwoParts.balanced false 2 := by
  apply identify _ ![Sum.inl 0,Sum.inl 1,Sum.inr 0,Sum.inr 1] (by constructor <;> decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [TwoParts.graph] <;> decide

private def diamondIso : pattern 4 31 ≃g TwoParts.balanced true 2 := by
  apply identify _ ![Sum.inl 0,Sum.inl 1,Sum.inr 0,Sum.inr 1] (by constructor <;> decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [TwoParts.graph] <;> decide

private def matchingIso : pattern 4 33 ≃g matchingHost 2 := by
  apply identify _ ![(0,false),(0,true),(1,false),(1,true)] (by constructor <;> decide)
  intro i j
  simp only [matchingHost]
  decide +revert

private def cliqueFourIso : pattern 4 63 ≃g completeGraph (Fin 4) := by
  apply identify _ id Function.bijective_id
  intro i j
  decide +revert

private def pathIso : pattern 4 37 ≃g pathGraph 4 := by
  apply identify _ id Function.bijective_id
  intro i j
  simp only [pathGraph_adj]; decide +revert

private def pawIso : pattern 4 53 ≃g Paw.graph := by
  apply identify _ ![(0,false),(0,true),(1,false),(1,true)] (by constructor <;> decide)
  intro i j
  simp only [Paw.graph,Paw.host,LocalGraph.matched]
  decide +revert

/-- Every nonempty graph without isolated vertices on at most four vertices
is isomorphic to one of the ten representatives of the paper's table. -/
theorem classified {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (small : Fintype.card V≤4)
    (noIsolates : ∀ v,∃ u,G.Adj v u) : Listed G := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u,adj⟩ := noIsolates v
  have lower : 1<Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v,u,adj.ne⟩
  rcases (show Fintype.card V=2 ∨ Fintype.card V=3 ∨ Fintype.card V=4 by omega) with h|h|h
  · let e := G.overFinIso h
    have live (v : Fin 2) : ∃ u,(G.overFin h).Adj v u := by
      obtain ⟨b,hit⟩ := noIsolates (e.symm v)
      exact ⟨e b,by simpa only [RelIso.apply_symm_apply] using e.map_rel_iff.mpr hit⟩
    rcases classify_two _ live with ⟨s⟩
    exact .edge ((e.trans s).trans edgeIso)
  · let e := G.overFinIso h
    have live (v : Fin 3) : ∃ u,(G.overFin h).Adj v u := by
      obtain ⟨b,hit⟩ := noIsolates (e.symm v)
      exact ⟨e b,by simpa only [RelIso.apply_symm_apply] using e.map_rel_iff.mpr hit⟩
    rcases classify_three _ live with s|s
    · exact .starTwo ((e.trans s.some).trans starTwoIso)
    · exact .triangle ((e.trans s.some).trans triangleIso)
  · let e := G.overFinIso h
    have live (v : Fin 4) : ∃ u,(G.overFin h).Adj v u := by
      obtain ⟨b,hit⟩ := noIsolates (e.symm v)
      exact ⟨e b,by simpa only [RelIso.apply_symm_apply] using e.map_rel_iff.mpr hit⟩
    rcases classify_four _ live with s|s|s|s|s|s|s
    · exact .starThree ((e.trans s.some).trans starThreeIso)
    · exact .square ((e.trans s.some).trans squareIso)
    · exact .diamond ((e.trans s.some).trans diamondIso)
    · exact .matching ((e.trans s.some).trans matchingIso)
    · exact .cliqueFour ((e.trans s.some).trans cliqueFourIso)
    · exact .path ((e.trans s.some).trans pathIso)
    · exact .paw ((e.trans s.some).trans pawIso)

end
end EdgeInducibility.SmallOrders
