import RedBlue.WindowCounts
import RedBlue.Bisect

namespace RedBlue
open Finset ConvexHoles Real
open scoped Classical
noncomputable section

/-- Count the red and blue rays in the chosen semicircle. The red apex is
counted in the geometric half-plane and omitted from the sweep order. -/
theorem balanced_window {R B : Finset Point} (dis : Disjoint R B)
    (gp : GeneralPosition (R∪B)) (balance : R.card≤B.card) {c : Point}
    (cr : c∈R) (five : 5≤R.card) :
    ∃ t : ℝ, ∃ tl : -π≤t, ∃ th : t≤π,
      let W := windowOfCut (R∪B) c gp (mem_union_left _ cr) t tl th
      2 ≤ (W.angles R).card ∧ R.card ≤ 2*(W.angles R).card+1 ∧
        (W.angles R).card ≤ (W.angles B).card := by
  obtain ⟨L,nz,_,red,_,blue⟩ := bisect_at_red R B dis gp cr (by omega)
  obtain ⟨t,tl,th,same⟩ := halfplane_cut_angle L nz c
  refine ⟨t,tl,th,?_⟩
  let W := windowOfCut (R∪B) c gp (mem_union_left _ cr) t tl th
  have window : ∀ E : Finset Point, E ⊆ R∪B →
      W.rays ∩ E = (E.filter (fun x => L c ≤ L x)).erase c := by
    intro E sub
    ext x
    change x∈(((R∪B).erase c).filter (fun z => t+π≤cutAngle t c z)) ∩ E ↔ _
    simp only [mem_inter,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.1.1,h.2,(same x h.1.1.1).mpr h.1.2⟩,
      fun h => ⟨⟨⟨h.1,sub h.2.1⟩,(same x h.1).mp h.2.2⟩,h.2.1⟩⟩
  have counted : c∈R.filter (fun x => L c≤L x) := mem_filter.mpr ⟨cr,le_rfl⟩
  have absent : c∉B.filter (fun x => L c≤L x) := fun h => Finset.disjoint_left.mp dis cr (mem_filter.mp h).1
  have r : (W.angles R).card+1 = (R.card+2)/2 := by
    rw [W.angles_card,window _ subset_union_left,card_erase_add_one counted,red]
  have b : B.card ≤ 2*(W.angles B).card := by
    rwa [W.angles_card,window _ subset_union_right,erase_eq_of_notMem absent]
  change 2 ≤ (W.angles R).card ∧ R.card ≤ 2*(W.angles R).card+1 ∧ (W.angles R).card ≤ (W.angles B).card
  omega

end
end RedBlue
