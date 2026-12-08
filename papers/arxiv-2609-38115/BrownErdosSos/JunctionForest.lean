import BrownErdosSos.Conflicts

namespace BrownErdosSos.Alteration
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {N q : ℕ}

theorem scope_sum (B : Graph V) (F : Fin q→Transversal V N) :
    ∑ x∈usedMarks B F,(junctionScope F x).card=q*B.card := by
  have each (p : B) : ∑ z∈imagesAt F p.val,(junctionScope F (B:=B) ⟨p,z⟩).card=q := by
    have count := card_eq_sum_card_fiberwise (s:=univ) (t:=imagesAt F p.val)
      (f:=fun i=>restriction p.val (F i)) (fun i _=>mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    simpa only [junctionScope,card_univ,Fintype.card_fin] using count.symm
  simp [usedMarks,sum_sigma,each,Nat.mul_comm]

theorem scope_pos (B : Graph V) (F : Fin q→Transversal V N) {x : Mark B N}
    (h : x∈usedMarks B F) : 0<(junctionScope F x).card := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sigma.mp h).2
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem overlap_eq_junction_sum (B : Graph V) (F : Fin q→Transversal V N) :
    dangerousOverlap B F=∑x∈junctions B F,((junctionScope F x).card-1) := by
  have sums : ∑x∈usedMarks B F,((junctionScope F x).card-1)+
      (usedMarks B F).card=q*B.card := by
    rw [← scope_sum B F,card_eq_sum_ones (usedMarks B F),←sum_add_distrib]
    exact sum_congr rfl fun x hx=>by have := scope_pos B F hx; omega
  have removed : ∑x∈junctions B F,((junctionScope F x).card-1)=
      ∑x∈usedMarks B F,((junctionScope F x).card-1) := by
    rw [junctions,sum_filter]
    apply sum_congr rfl
    intro x hx
    split_ifs <;> omega
  have total := usedMarks_add_overlap B F
  omega

theorem junction_edges (B : Graph V) (F : Fin q→Transversal V N) :
    (junctionGraph B F).edgeFinset.card=dangerousOverlap B F+(junctions B F).card := by
  rw [junctionGraph,←incidence_count (fun (x : junctions B F)=>junctionScope F x.val)]
  change ∑i∈(junctions B F).attach,(junctionScope F i.val).card=_
  rw [sum_attach (junctions B F) (fun x=>(junctionScope F x).card),overlap_eq_junction_sum,
    card_eq_sum_ones (junctions B F),←sum_add_distrib]
  exact sum_congr rfl fun x hx=>by have := (mem_filter.mp hx).2; omega

/-- Fact 3.17, including the tree characterization at the maximum overlap. -/
theorem fact3_17 (B : Graph V) (F : Fin q→Transversal V N) (pos : 0<q)
    (forest : (junctionGraph B F).IsAcyclic) : dangerousOverlap B F≤q-1 ∧
    (dangerousOverlap B F=q-1 → (junctionGraph B F).IsTree) := by
  letI : NeZero q := ⟨by omega⟩
  let G := junctionGraph B F
  obtain ⟨T,le,_,tree⟩ := (connected_top (V:=↥(junctions B F) ⊕ Fin q)).exists_isTree_le_of_le_of_isAcyclic
    (show G≤⊤ from le_top) forest
  have cardT := tree.card_edgeFinset
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at cardT
  have sub := edgeFinset_mono le
  have sz := card_le_card sub
  have edge : G.edgeFinset.card=dangerousOverlap B F+(junctions B F).card := junction_edges B F
  refine ⟨by omega,fun eq=>?_⟩
  have same := edgeFinset_inj.mp (eq_of_subset_of_card_le sub (by omega))
  change G.IsTree
  rw [same]
  exact tree

theorem junction_at_equality (B : Graph V) (F : Fin q→Transversal V N) (two : 2≤q)
    (forest : (junctionGraph B F).IsAcyclic) (eq : dangerousOverlap B F=q-1) (i : Fin q) :
    ∃ x∈junctions B F, i∈junctionScope F x := by
  letI : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr two
  letI : Nontrivial (↥(junctions B F) ⊕ Fin q) := Sum.inr_injective.nontrivial
  have connected := ((fact3_17 B F (by omega) forest).2 eq).connected
  obtain ⟨v,adj⟩ := connected.preconnected.exists_adj_of_nontrivial (.inr i)
  cases v with
  | inl x => exact ⟨x.val,x.prop,adj⟩
  | inr j => exact False.elim adj

end
end BrownErdosSos.Alteration
