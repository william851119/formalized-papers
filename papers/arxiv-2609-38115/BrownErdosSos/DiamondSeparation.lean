import BrownErdosSos.DiamondGrowth

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {t d k : ℕ} {P : Run V} {e f q : Finset V}

theorem Candidate.not_prior (cand : Candidate P t q) : ¬q⊆vertices P.prior := by
  obtain ⟨x,hx⟩ := cand.newPoint
  exact fun sub=>(mem_sdiff.mp (mem_inter.mp hx).2).2 (sub (mem_inter.mp hx).1)
theorem Candidate.not_last (cand : Candidate P t q) : ¬q⊆P.last := by
  obtain ⟨x,hx⟩ := cand.oldPoint
  exact fun sub=>(mem_sdiff.mp (mem_inter.mp hx).2).2 (sub (mem_inter.mp hx).1)

theorem step_meets (h : Legal H t P) (a : Extension H t P e f)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    ∃q s,Candidate P t q ∧ Candidate P t s ∧ q≠s ∧
      e∩vertices P.all=q ∧ f∩vertices (insert e P.all)=s := by
  obtain ⟨q,s,cq,cs,ne,qe,sf⟩ := a.candidates
  have old := h.all_growth
  have qB := cq.inside.trans (vertices_mono P.main_sub)
  have sB := cs.inside.trans (vertices_mono (P.main_sub.trans (subset_insert e P.all)))
  have sub := insert_subset a.main_mem h.inside
  have fu : f∉insert e P.all := by simp [a.different.symm,a.new_side]
  exact ⟨q,s,cq,cs,ne,old.meet_eq a.new_main cq.size qB qe sub un hk free clean,
    (old.attach_set a.new_main cq.size qB qe).meet_eq fu cs.size sB sf
      (insert_subset a.side_mem sub) un hk free clean⟩

theorem Legal.earlier_meet (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) {a} (mem : a∈P.all) :
    a=P.last ∨ a∩vertices P.main⊆vertices P.prior := by
  cases h with
  | @root a b ha hb ne meet =>
    rw [Run.root_all,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (vertices_singleton _ ▸ inter_subset_left)
  | @step B e f h ext =>
    obtain ⟨q,s,cq,cs,_,qe,sf⟩ := step_meets h ext un hk free clean
    rw [Run.step_all,mem_insert,mem_insert] at mem
    rcases mem with rfl|rfl|old
    · right
      intro v hv
      obtain ⟨vf,vm⟩ := mem_inter.mp hv
      have inc : insert e B.main⊆insert e B.all := insert_subset_insert _ B.main_sub
      exact cs.inside (sf ▸ mem_inter.mpr ⟨vf,vertices_mono inc vm⟩)
    · exact Or.inl rfl
    · right
      intro v hv
      obtain ⟨va,vm⟩ := mem_inter.mp hv
      change v∈vertices (insert e B.main) at vm
      rw [vertices_insert,mem_union] at vm
      exact vm.elim (fun ve=>cq.inside (qe ▸ mem_inter.mpr ⟨ve,edge_subset_vertices old va⟩)) id

theorem Legal.misses (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) (cand : Candidate P t q)
    {a} (mem : a∈P.all) : ¬q⊆a := by
  rcases h.earlier_meet un hk free clean mem with rfl|small
  · exact cand.not_last
  · exact fun v=>cand.not_prior ((subset_inter v cand.inside).trans small)

theorem step_no_neighbors (h : Legal H t P) (a : Extension H t P e f)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    (∀x∈P.all,(e∩x).card<t) ∧ (∀x∈insert e P.all,(f∩x).card<t) := by
  obtain ⟨q,s,cq,cs,ne,qe,sf⟩ := step_meets h a un hk free clean
  constructor
  · intro x hx
    by_contra! large
    have le := inter_subset_inter_left (s:=e) (edge_subset_vertices hx)
    rw [qe] at le
    have eq := eq_of_subset_of_card_le le (cq.size ▸ large)
    exact h.misses un hk free clean cq hx (eq ▸ inter_subset_right)
  · intro x hx
    by_contra! large
    have le := inter_subset_inter_left (s:=f) (edge_subset_vertices hx)
    rw [sf] at le
    have eq := eq_of_subset_of_card_le le (cs.size ▸ large)
    have sx : s⊆x := eq ▸ inter_subset_right
    rcases mem_insert.mp hx with rfl|old
    · have sq : s⊆q := qe ▸ subset_inter sx (cs.inside.trans (vertices_mono P.main_sub))
      exact ne (eq_of_subset_of_card_le sq (by rw [cs.size,cq.size])).symm
    · exact h.misses un hk free clean cs old sx

end
end BrownErdosSos.EvenUpper
