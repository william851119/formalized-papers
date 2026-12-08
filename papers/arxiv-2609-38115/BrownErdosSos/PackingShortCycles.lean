import BrownErdosSos.PackingForestComponent

namespace BrownErdosSos.Packing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Finite W] {r t k : ℕ} {S : Seed V r t}
abbrev Node (V W : Type*) := (V↪W) ⊕ LocalFactor V W

private def piece (E : Family V W) (k : ℕ) : Node V W → Family V W
  | .inl f => if f∈E then {f} else ∅
  | .inr (.inl _) => ∅
  | .inr (.inr C) => if C⊆E ∧ C.card≤k then C else ∅

private def seen (S : Seed V r t) (k : ℕ) (A : Family V W) : Node V W→Prop
  | .inl f => f∈A
  | .inr i => ∃f,Inc S k A f i

private theorem walk_all {U : Type*} {G : SimpleGraph U} {u v : U} (w : G.Walk u v)
    (P : U→Prop) (start : P u)
    (step : ∀a∈w.support,∀b∈w.support,G.Adj a b→P a→P b) : ∀a∈w.support,P a := by
  induction w with
  | nil => simpa using start
  | @cons u v x e w ih =>
    have rest : ∀a∈w.support,P a := ih (step u (by simp) v (by simp) e start)
      (fun a ha b hb=>step a (by simp [ha]) b (by simp [hb]))
    simpa [start] using rest

private theorem no_root_cycle {E : Family V W} {blue : Graph W}
    (fit : t≤r) (ht : 0<t) (hk : 2≤k) (strict : StrictFree S.E (r-t) t k)
    (adm : ∀f∈E,Admissible S blue f) (L : ℕ)
    (spread : ∀P⊆E,P.card≤k*(L+1)→Spread t P)
    (f : V↪W) (w : (view S k E).Walk (.inl f) (.inl f)) (cy : w.IsCycle) (len : w.length≤L) : False := by
  let U := w.support.toFinset
  let P := U.biUnion (piece E k)
  have bound (z : Node V W) : (piece E k z).card≤k ∧ piece E k z⊆E := by
    cases z with
    | inl g =>
      by_cases h : g∈E
      · simp [piece,h,show 1≤k by omega]
      · simp [piece,h]
    | inr i =>
      cases i with
      | inl => simp [piece]
      | inr C => by_cases h : C⊆E ∧ C.card≤k <;> simp [piece,h]
  have sub : P⊆E := fun _ h=>by obtain ⟨z,_,m⟩ := mem_biUnion.mp h; exact (bound z).2 m
  have size : P.card≤k*(L+1) := by
    have le : P.card≤U.card*k := card_biUnion_le.trans (sum_le_card_nsmul _ _ k fun z _=>(bound z).1)
    have n : U.card≤w.length+1 := (List.toFinset_card_le ..).trans_eq w.length_support
    rw [Nat.mul_comm k]
    exact le.trans (Nat.mul_le_mul_right _ (by omega))
  have portion {z : Node V W} (h : z∈w.support) : piece E k z⊆P :=
    subset_biUnion_of_mem _ (List.mem_toFinset.mpr h)
  have inP {g : V↪W} (h : Sum.inl g∈w.support) (ge : g∈E) : g∈P :=
    portion h (by simp [piece,ge])
  have factorP {C : Family V W} (h : Sum.inr (.inr C)∈w.support) (ce : C⊆E)
      (min : minimalConflict S k C) : C⊆P := by
    letI := Fintype.ofFinite W
    have count := (conflict_size C fit hk min).2
    simpa only [piece,if_pos (And.intro ce count)] using portion h
  have first := w.adj_getVert_succ (i:=0) (by have := cy.three_le_length; omega)
  rw [Walk.getVert_zero] at first
  have fe : f∈E := by
    cases he : w.getVert 1 with
    | inl => rw [he] at first; exact first.elim
    | inr i => rw [he] at first; exact inc_member first
  obtain ⟨A,ap,fa,forest,closed⟩ := local_forest fit ht strict (spread P sub size)
    (fun g h=>adm g (sub h)) (inP w.start_mem_support fe)
  have upgrade {g i} (mem : Inc S k E g i) (ga : g∈A) (vis : Sum.inr i∈w.support) : Inc S k A g i := by
    cases i with
    | inl p => exact ⟨ga,mem.2⟩
    | inr C =>
      obtain ⟨gc,ce,three,bad⟩ := mem
      exact ⟨gc,closed C (factorP vis ce bad) (.conflict bad three) ⟨g,mem_inter.mpr ⟨ga,gc⟩⟩,three,bad⟩
  have visited := walk_all w (seen S k A) fa (by
    rintro (g|i) a (h|j) b touch prop
    · exact touch.elim
    · exact ⟨g,upgrade touch prop b⟩
    · obtain ⟨g,inc⟩ := prop
      cases i with
      | inl p =>
        by_cases eq : g=h
        · exact eq ▸ inc.1
        have pair := closed {g,h} (insert_subset (ap inc.1) (singleton_subset_iff.mpr (inP b touch.1)))
          (.pair eq inc.2 touch.2) ⟨g,mem_inter.mpr ⟨inc.1,mem_insert_self ..⟩⟩
        exact pair (by simp)
      | inr C => exact inc.2.1 touch.1
    · exact touch.elim)
  have within : ∀e∈w.edges,e∈(view S k A).edgeSet := by
    rintro ⟨x,y⟩ he
    have xy := w.adj_of_mem_edges he
    have xs := w.fst_mem_support_of_mem_edges he
    have ys := w.snd_mem_support_of_mem_edges he
    cases x with
    | inl g =>
      cases y with
      | inl => exact xy.elim
      | inr i => exact upgrade xy (visited _ xs) ys
    | inr i =>
      cases y with
      | inl g => exact upgrade xy (visited _ ys) xs
      | inr => exact xy.elim
  exact forest (w.transfer _ within) (cy.transfer within)

theorem no_short_cycle {E : Family V W} {blue : Graph W}
    (fit : t≤r) (ht : 0<t) (hk : 2≤k) (strict : StrictFree S.E (r-t) t k)
    (adm : ∀f∈E,Admissible S blue f) (L : ℕ) (spread : ∀P⊆E,P.card≤k*(L+1)→Spread t P)
    (v : Node V W) (w : (view S k E).Walk v v) (cy : w.IsCycle) : L<w.length := by
  by_contra! short
  cases v with
  | inl f => exact no_root_cycle fit ht hk strict adm L spread f w cy short
  | inr i =>
    have first := w.adj_getVert_succ (i:=0) (by have := cy.three_le_length; omega)
    rw [Walk.getVert_zero] at first
    cases he : w.getVert 1 with
    | inr => rw [he] at first; exact first.elim
    | inl f =>
      have mem : Sum.inl f∈w.support := he ▸ w.getVert_mem_support 1
      exact no_root_cycle fit ht hk strict adm L spread f (w.rotate _ mem) (cy.rotate mem)
        (by simpa using short)

end
end BrownErdosSos.Packing
