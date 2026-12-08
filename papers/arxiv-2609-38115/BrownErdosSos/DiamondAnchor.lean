import BrownErdosSos.GrowthChain

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H K : Graph V} {t : ℕ} {P : Run V}

theorem Legal.side_meet (h : Legal H t P) {x : Finset V} (mem : x∈P.sides) :
    t≤(x∩vertices P.main).card := by
  induction h with
  | root => exact False.elim (notMem_empty _ mem)
  | @step B e f old add ih =>
    rcases mem_insert.mp mem with eq|xb
    · subst x
      obtain ⟨_,s,_,cs,_,_,sf⟩ := add.candidates
      exact cs.size ▸ card_le_card (subset_inter sf (cs.inside.trans (vertices_mono (subset_insert ..))))
    · exact (ih xb).trans (card_le_card (inter_subset_inter_left (vertices_mono (subset_insert ..))))

private theorem after_old (P : Run V) {e f} (add : Extension H t P e f) :
    Chain t P.all (P.step e f).all := by
  obtain ⟨q,s,cq,cs,_,qe,sf⟩ := add.candidates
  rw [Run.step_all]
  apply ((Chain.refl (A:=P.all)).add add.new_main
    (cq.size ▸ card_le_card (subset_inter qe (cq.inside.trans (vertices_mono P.main_sub))))).add
  · simp [add.different.symm,add.new_side]
  · exact cs.size ▸ card_le_card (subset_inter sf
      (cs.inside.trans (vertices_mono (P.main_sub.trans (subset_insert ..)))))

private theorem anchor_new {x y e f : Finset V} (h : Legal H t P) (add : Extension H t P e f)
    (pair : (x=e ∧ y=f) ∨ (x=f ∧ y=e)) {q s : Finset V} (cq : Candidate P t q)
    (cs : Candidate P t s) (qx : q⊆x) (sy : s⊆y) (fresh : x∉P.all)
    (hit : x∈K) (none : Disjoint P.all K) :
    ∃ a∈K,∃ B : Graph V,a∈B ∧ B∩K={a} ∧ B.card≤(P.step e f).main.card ∧
      Growth t B ∧ Chain t B (P.step e f).all := by
  let B := insert x P.main
  have start : Growth t P.main := by simpa using h.growth (empty_subset P.sides)
  have out : x∉P.main := fun mem=>fresh (P.main_sub mem)
  have left : B∩K={x} := by
    ext a
    simp only [B,mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨c,k⟩=>c.resolve_right (fun ab=>disjoint_left.mp none (P.main_sub ab) k),
      fun eq=>⟨Or.inl eq,eq.symm ▸ hit⟩⟩
  have total : (P.step e f).all=insert y (insert x P.all) := by
    rw [Run.step_all]
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact insert_comm ..
  refine ⟨x,hit,B,mem_insert_self ..,left,?_,start.attach_set out cq.size cq.inside qx,?_⟩
  · simp only [B,Run.main,card_insert_of_notMem out,card_insert_of_notMem
      (show e∉P.main from fun v=>add.new_main (P.main_sub v)),le_refl]
  · rw [total]
    apply Chain.attach_many (insert_subset (mem_insert_of_mem (mem_insert_self ..))
      (P.main_sub.trans ((subset_insert x P.all).trans (subset_insert ..))))
    intro a mem ab
    rcases mem_insert.mp mem with rfl|mem
    · exact cs.size ▸ card_le_card (subset_inter sy (cs.inside.trans (vertices_mono (subset_insert ..))))
    rcases mem_insert.mp mem with rfl|old
    · exact (ab (mem_insert_self ..)).elim
    rcases mem_union.mp old with main|side
    · exact (ab (mem_insert_of_mem main)).elim
    · exact (h.side_meet side).trans (card_le_card (inter_subset_inter_left (vertices_mono (subset_insert ..))))

/-- Choose the earliest shared edge. Together with earlier main edges it
meets the other run in this single edge, and can be extended to the full run. -/
theorem Legal.anchor (h : Legal H t P) (hit : (P.all∩K).Nonempty) :
    ∃a∈K,∃B : Graph V,a∈B ∧ B∩K={a} ∧ B.card≤P.main.card ∧ Growth t B ∧ Chain t B P.all := by
  induction h with
  | @root a b ha hb ne meet =>
    obtain ⟨x,hx⟩ := hit
    obtain ⟨mem,xk⟩ := mem_inter.mp hx
    rw [Run.root_all] at mem ⊢
    have cap : 1≤({b,a} : Graph V).card := card_pos.mpr (insert_nonempty ..)
    refine ⟨x,xk,{x},mem_singleton_self _,by simp [xk],by simp [Run.main,ne],.one _,?_⟩
    rcases mem_insert.mp mem with rfl|h
    · rw [pair_comm]; exact (Chain.refl).add (by simpa using ne.symm)
        (by simpa [inter_comm] using meet.ge)
    · obtain rfl := mem_singleton.mp h
      exact Chain.refl.add (by simpa using ne) (by simpa using meet.ge)
  | @step B e f old add ih =>
    by_cases early : (B.all∩K).Nonempty
    · obtain ⟨x,xk,S,xs,sk,card,gr,ext⟩ := ih early
      exact ⟨x,xk,S,xs,sk,card.trans (card_le_card (subset_insert e _)),gr,ext.trans (after_old B add)⟩
    have none : Disjoint B.all K := disjoint_left.mpr fun v hx hk=>early ⟨v,mem_inter.mpr ⟨hx,hk⟩⟩
    obtain ⟨q,s,cq,cs,ne,qe,sf⟩ := add.candidates
    obtain ⟨x,hx⟩ := hit
    obtain ⟨mem,xk⟩ := mem_inter.mp hx
    rw [Run.step_all,mem_insert,mem_insert] at mem
    rcases mem with rfl|rfl|oldmem
    · exact anchor_new old add (Or.inr ⟨rfl,rfl⟩) cs cq sf qe add.new_side xk none
    · exact anchor_new old add (Or.inl ⟨rfl,rfl⟩) cq cs qe sf add.new_main xk none
    · exact (disjoint_left.mp none oldmem xk).elim

end
end BrownErdosSos.EvenUpper
