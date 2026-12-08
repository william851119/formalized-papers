import BrownErdosSos.PackingCycleAtoms
import BrownErdosSos.PackingForestUnion

namespace BrownErdosSos.Packing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Finite W] {r t k : ℕ} {S : Seed V r t}
variable {A B : Family V W} {blue : Graph W}

omit [Finite W] in
private theorem inc_union (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k)
    (a : TreeSize t A) (b : TreeSize t B) (sp : Spread t (A∪B)) {f i} :
    Inc S k (A∪B) f i ↔ Inc S k A f i ∨ Inc S k B f i := by
  constructor
  · cases i with
    | inl p =>
      intro ⟨h,hp⟩
      exact (mem_union.mp h).elim (fun fa=>Or.inl ⟨fa,hp⟩) (fun fb=>Or.inr ⟨fb,hp⟩)
    | inr C =>
      intro ⟨fc,sub,three,bad⟩
      obtain ⟨c,tiny⟩ := conflict_tree fit ht strict bad three (sp.sub sub)
      exact (no_straddling sp a b sub three c tiny).elim
        (fun ca=>Or.inl ⟨fc,ca,three,bad⟩) (fun cb=>Or.inr ⟨fc,cb,three,bad⟩)
  · exact fun h=>h.elim (inc_mono subset_union_left) (inc_mono subset_union_right)

theorem merge_forest (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k)
    (adm : ∀f∈A∪B,Admissible S blue f) (sp : Spread t (A∪B))
    (a : TreeSize t A) (b : TreeSize t B) {y : V↪W} (common : A∩B={y})
    (fa : (view S k A).IsAcyclic) (fb : (view S k B).IsAcyclic) :
    (view S k (A∪B)).IsAcyclic := by
  letI := Fintype.ofFinite W
  have yAB : y∈A∩B := common ▸ mem_singleton_self y
  have ya := (mem_inter.mp yAB).1
  have yb := (mem_inter.mp yAB).2
  have merge := tree_union sp a b ⟨y,yAB⟩
  have shared := merge.2.2
  rw [common,labels_singleton] at shared
  have eq : view S k (A∪B)=view S k A ⊔ view S k B := by
    ext x z
    rcases x with f|i <;> rcases z with g|j
    · exact ⟨False.elim,fun h=>h.elim id id⟩
    · exact inc_union fit ht strict a b sp
    · exact inc_union fit ht strict a b sp
    · exact ⟨False.elim,fun h=>h.elim id id⟩
  rw [eq]
  apply forest_union _ _ fa fb (.inl y)
  intro x hx hz
  obtain ⟨v,adj⟩ := hx
  obtain ⟨w,adj'⟩ := hz
  rcases x with f|i
  · cases v with
    | inl => exact adj.elim
    | inr i =>
      cases w with
      | inl => exact adj'.elim
      | inr j =>
        have mem := mem_inter.mpr ⟨inc_member adj,inc_member adj'⟩
        have fy : f=y := mem_singleton.mp (common ▸ mem)
        rw [fy]
  · cases v with
    | inr => exact adj.elim
    | inl f =>
      cases w with
      | inr => exact adj'.elim
      | inl g =>
        cases i with
        | inl p =>
          have ip := subset_inter (reserved_in_labels adj.1 adj.2) (reserved_in_labels adj'.1 adj'.2)
          rw [shared] at ip
          have px := reserved_data adj.2
          have blueP := (adm f (mem_union_left _ adj.1) p px.1 px.2).mp adj.2
          have yp := (adm y (mem_union_left _ ya) p ip px.2).mpr blueP
          exact Adj.reachable (show ((view S k A)⊓view S k B).Adj (.inl y) (.inr (.inl p)) from
            ⟨⟨ya,yp⟩,⟨yb,yp⟩⟩)
        | inr C =>
          have cc := card_le_card (subset_inter adj.2.1 adj'.2.1)
          rw [common,card_singleton] at cc
          have three := adj.2.2.1
          omega

end
end BrownErdosSos.Packing
