import BrownErdosSos.Candidates

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H D : Graph V} {t d k : ℕ} {P : Run V}

def IsDiamond (H : Graph V) (t : ℕ) (D : Graph V) :=
  ∃a∈H,∃b∈H,b≠a ∧ (b∩a).card=t ∧ D={b,a}

def diamonds (H : Graph V) (t : ℕ) := H.powerset.filter (IsDiamond H t)

theorem IsDiamond.mem (h : IsDiamond H t D) : D∈diamonds H t := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩
  obtain ⟨a,ha,b,hb,_,_,rfl⟩ := h
  exact insert_subset hb (singleton_subset_iff.mpr ha)

structure MarkedDiamond (H : Graph V) (t : ℕ) (D : Graph V) where
  run : Run V
  legal : Legal H t run
  root_eq : run.diamond=D
  left : Finset V
  right : Finset V
  left_candidate : Candidate run t left
  right_candidate : Candidate run t right
  distinct : left≠right
  left_missing : left∉shadow H t
  right_missing : right∉shadow H t

theorem Legal.unique_candidate (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) {e q s : Finset V}
    (eh : e∈H) (cq : Candidate P t q) (cs : Candidate P t s) (qe : q⊆e) (se : s⊆e) : q=s := by
  have fresh : e∉P.main := fun a=>h.misses un hk free clean cq (P.main_sub a) qe
  have gr : Growth t P.main := by simpa using h.growth (U:=∅) (empty_subset _)
  have sub := insert_subset eh (P.main_sub.trans h.inside)
  exact (gr.meet_eq fresh cq.size cq.inside qe sub un hk free clean).symm.trans
    (gr.meet_eq fresh cs.size cs.inside se sub un hk free clean)

theorem two_missing (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k) (ht : 2≤t)
    (hd : 0<d) (r4 : 4≤d+t) (free : Free H (d*k+t) k) (clean : Clean H d t k)
    (terminal : ¬∃ e f,Extension H t P e f) :
    ∃q s,Candidate P t q ∧ Candidate P t s ∧ q≠s ∧ q∉shadow H t ∧ s∉shadow H t := by
  let C := candidates P t
  have many : 3≤C.card := three_candidates h un hk ht hd r4 free clean
  have cap : (C∩shadow H t).card≤1 := by
    by_contra! big
    obtain ⟨q,hq,s,hs,ne⟩ := one_lt_card.mp big
    obtain ⟨cq,shq⟩ := mem_inter.mp hq
    obtain ⟨cs,shs⟩ := mem_inter.mp hs
    have c₁ := mem_candidates.mp cq
    have c₂ := mem_candidates.mp cs
    obtain ⟨e,eh,qe,_⟩ := mem_shadow.mp shq
    obtain ⟨f,fh,sf,_⟩ := mem_shadow.mp shs
    have diff : e≠f := fun eq=>ne (h.unique_candidate un hk free clean eh c₁ c₂ qe (eq ▸ sf))
    exact terminal ⟨e,f,eh,fh,fun mem=>h.misses un hk free clean c₁ mem qe,
      fun mem=>h.misses un hk free clean c₂ mem sf,diff,q,s,c₁,c₂,ne,qe,sf⟩
  have balance := card_sdiff_add_card_inter C (shadow H t)
  obtain ⟨q,hq,s,hs,ne⟩ := one_lt_card.mp (show 1<(C\shadow H t).card by omega)
  exact ⟨q,s,mem_candidates.mp (mem_sdiff.mp hq).1,mem_candidates.mp (mem_sdiff.mp hs).1,
    ne,(mem_sdiff.mp hq).2,(mem_sdiff.mp hs).2⟩

theorem exists_markedDiamond (diamond : IsDiamond H t D) (un : Uniform H (d+t)) (hk : 0<k)
    (ht : 2≤t) (hd : 0<d) (r4 : 4≤d+t) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    Nonempty (MarkedDiamond H t D) := by
  obtain ⟨a,ha,b,hb,ne,meet,rfl⟩ := diamond
  obtain ⟨Q,legal,root,term⟩ := (Legal.root ha hb ne meet).terminal
  obtain ⟨q,s,cq,cs,qs,qm,sm⟩ := two_missing legal un hk ht hd r4 free clean term
  exact ⟨⟨Q,legal,root,q,s,cq,cs,qs,qm,sm⟩⟩

end
end BrownErdosSos.EvenUpper
