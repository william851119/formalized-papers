import BrownErdosSos.Tree

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- An edge order in which each new edge shares t vertices with the
preceding union. The t shared vertices may belong to several earlier edges. -/
inductive Growth (t : ℕ) : Graph V → Prop where
  | one (e : Finset V) : Growth t {e}
  | add {F : Graph V} {e : Finset V} (prev : Growth t F) (fresh : e∉F)
      (meet : t≤(e∩vertices F).card) : Growth t (insert e F)

variable {t d k : ℕ} {H B : Graph V}

theorem Growth.nonempty (h : Growth t B) : B.Nonempty := by
  cases h with
  | one => exact singleton_nonempty _
  | add => exact insert_nonempty ..

theorem Growth.prefix (h : Growth t B) {a : ℕ} (pos : 0<a) (hi : a≤B.card) :
    ∃ A⊆B,Growth t A ∧ A.card=a := by
  induction h with
  | one e =>
    have eq : a=1 := by rw [card_singleton] at hi; omega
    exact ⟨_,Subset.rfl,.one _,by simp [eq]⟩
  | @add F e prev fresh meet ih =>
    by_cases atEnd : (insert e F).card=a
    · exact ⟨_,Subset.rfl,prev.add fresh meet,atEnd⟩
    rw [card_insert_of_notMem fresh] at hi atEnd
    obtain ⟨A,sub,gr,ac⟩ := ih (by omega)
    exact ⟨A,sub.trans (subset_insert ..),gr,ac⟩

theorem Growth.span (h : Growth t B) (un : Uniform B (d+t)) : (vertices B).card≤d*B.card+t := by
  induction h with
  | one e => simpa using (un e (mem_singleton_self _)).le
  | @add F e prev fresh meet ih =>
    have old := ih (un.mono (subset_insert ..))
    have count := card_union_add_card_inter e (vertices F)
    rw [un e (mem_insert_self ..)] at count
    rw [vertices_insert,card_insert_of_notMem fresh,Nat.mul_succ]
    omega

theorem Growth.realizes (h : Growth t B) (un : Uniform B (d+t)) {a : ℕ} (pos : 0<a) (hi : a≤B.card) :
    Realizes B d t a := by
  obtain ⟨A,sub,gr,ac⟩ := h.prefix pos hi
  exact ⟨pos,A,sub,ac,by simpa [ac] using gr.span (un.mono sub)⟩

theorem Growth.tight (h : Growth t B) (sub : B⊆H) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) : B.card<k ∧ (vertices B).card=d*B.card+t := by
  have uni := un.mono sub
  have small : B.card<k := by
    by_contra! many
    obtain ⟨_,A,ab,ac,av⟩ := h.realizes uni hk many
    exact av.not_gt (free A (ab.trans sub) ac)
  have pos := card_pos.mpr h.nonempty
  have rem := remSize_spec hk pos
  refine ⟨small,le_antisymm (h.span uni) ?_⟩
  by_contra! few
  exact clean _ sub ⟨pos,small,few,h.realizes uni rem.1 rem.2.1⟩

theorem Growth.attach_set {q e : Finset V} (old : Growth t B) (fresh : e∉B)
    (size : q.card=t) (qb : q⊆vertices B) (qe : q⊆e) : Growth t (insert e B) :=
  old.add fresh (size ▸ card_le_card (subset_inter qe qb))

theorem Growth.meet_eq {q e : Finset V} (old : Growth t B) (fresh : e∉B)
    (size : q.card=t) (qb : q⊆vertices B) (qe : q⊆e) (sub : insert e B⊆H)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    e∩vertices B=q := by
  have before := (old.tight ((subset_insert ..).trans sub) un hk free clean).2
  have after := ((old.attach_set fresh size qb qe).tight sub un hk free clean).2
  rw [vertices_insert,card_insert_of_notMem fresh,Nat.mul_succ] at after
  have acc := card_union_add_card_inter e (vertices B)
  rw [un e (sub (mem_insert_self ..)),before,after] at acc
  exact (eq_of_subset_of_card_le (subset_inter qe qb) (by omega)).symm

end
end BrownErdosSos
