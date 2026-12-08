import BrownErdosSos.PackingThinCounts
import BrownErdosSos.NibbleSeparation
import BrownErdosSos.PackingPruned

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ} {S : Seed V r t}

def activeConflicts (S : Seed V r t) (k : ℕ) (A : Family V W) :=
  A.powerset.filter fun Q=>3≤Q.card ∧ minimalConflict S k Q

def factorModel (S : Seed V r t) (k : ℕ) (blue : Graph W) (A : Family V W) :
    Nibble.Factors (V↪W) (LocalFactor V W) where
  edges := A
  factors := blue.disjSum (activeConflicts S k A)
  resource := Sum.elim (fun _=>true) (fun _=>false)
  scope := Sum.elim (rootScope S A) id

theorem factor_incidence {blue : Graph W} {A : Family V W} (ok : ∀f∈A,Admissible S blue f) :
    (factorModel S k blue A).incidence=view S k A := by
  have edge (f : V↪W) (i : LocalFactor V W) :
      f∈A ∧ i∈(factorModel S k blue A).factors ∧ f∈(factorModel S k blue A).scope i ↔ Inc S k A f i := by
    cases i with
    | inl p =>
      simp only [factorModel,inl_mem_disjSum,Sum.elim_inl,rootScope,mem_filter,Inc]
      exact ⟨fun h=>h.2.2,fun h=>⟨h.1,reserved_blue (ok f h.1) h.2,h⟩⟩
    | inr Q =>
      simp only [factorModel,inr_mem_disjSum,activeConflicts,mem_filter,mem_powerset,Sum.elim_inr,id,Inc]
      exact ⟨fun h=>⟨h.2.2,h.2.1.1,h.2.1.2⟩,fun h=>⟨h.2.1 h.1,⟨h.2.1,h.2.2⟩,h.1⟩⟩
  ext (f|i) (g|j)
  · rfl
  · exact edge f j
  · exact edge g i
  · rfl

theorem pair_dense {A : Family V W} {blue : Graph W} (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2))
    (ok : ∀f∈A,Admissible S blue f) (bad : minimalConflict S k A) (two : A.card=2) : Dense t A := by
  obtain ⟨f,hf⟩ := card_pos.mp (by omega : 0<A.card)
  have sf : {f}⊆A := singleton_subset_iff.mpr hf
  have count := pair_extension_bound fit ht strict girth bad two blue ok f hf
  have diff := card_sdiff_add_card_eq_card (labels_mono' sf)
  rw [labels_singleton] at diff
  have one : (supportOf f).card=Fintype.card V := by simp [supportOf]
  have m := copy_dimension S fit
  unfold Dense
  rw [two,Nat.mul_two]
  omega

theorem factor_transfer {blue : Graph W} {A : Family V W} (ok : ∀f∈A,Admissible S blue f)
    (fit : t≤r) (ht : 0<t) (hk : 2≤k) (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2))
    (safe : ∀Q⊆A,Q.card=2→¬Dense t Q) {B} (legal : (factorModel S k blue A).legal B) :
    Matches S B ∧ ∀Q⊆B,¬minimalConflict S k Q := by
  classical
  letI : DecidableEq (V↪W) := Classical.decEq _
  obtain ⟨sub,protect⟩ := legal
  constructor
  · intro f hf g hg ne
    apply disjoint_left.mpr
    intro p pf pg
    have pblue := reserved_blue (ok f (sub hf)) pf
    have cap : (B∩rootScope S A p).card≤1 := by
      simpa [factorModel] using protect (.inl p) (inl_mem_disjSum.mpr pblue)
    apply ne
    apply card_le_one.mp cap _ (mem_inter.mpr ⟨hf,mem_filter.mpr ⟨sub hf,pf⟩⟩)
    exact mem_inter.mpr ⟨hg,mem_filter.mpr ⟨sub hg,pg⟩⟩
  intro Q qb bad
  have qa := qb.trans sub
  have size := conflict_size Q fit hk bad
  by_cases three : 3≤Q.card
  · have member : Q∈activeConflicts S k A := mem_filter.mpr ⟨mem_powerset.mpr qa,three,bad⟩
    have hh := protect (.inr Q) (inr_mem_disjSum.mpr member)
    simp [factorModel,qb] at hh
  · have two : Q.card=2 := by omega
    exact safe Q qa two (pair_dense fit ht strict girth (fun f h=>ok f (qa h)) bad two)

theorem factor_degrees {blue : Graph W} {E A : Family V W} {D C : ℕ}
    (ae : A⊆E) (fit : t≤r) (hk : 2≤k)
    (cap : ∀p∈blue,(rootScope S A p).card≤D)
    (lev : ∀f∈A,∀j,3≤j→j≤k→Thin.localDegree (conflictsOf S k j E) A f≤C*D^(j-1)) :
    Nibble.DegreeBounds (factorModel S k blue A) S.J.card k C D := by
  classical
  let H := factorModel S k blue A
  change Nibble.DegreeBounds H _ _ _ _
  constructor
  · rintro (p|Q) hi
    · exact filter_subset ..
    · exact mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hi)).1
  · rintro (p|Q) hi h
    · exact cap p (inl_mem_disjSum.mp hi)
    · cases h
  · intro f hf
    have incl : H.resources f⊆(relabel f S.J).map Function.Embedding.inl := by
      rintro (p|Q) h
      · simp only [H,Nibble.Factors.resources,Nibble.Factors.incident,factorModel,rootScope,mem_filter,
          Sum.elim_inl,inl_mem_disjSum,and_true] at h
        exact mem_map.mpr ⟨p,h.2.2,rfl⟩
      · simp [H,Nibble.Factors.resources,factorModel] at h
    exact (card_le_card incl).trans_eq (by simp)
  · rintro (p|Q) hi h
    · cases h
    · obtain ⟨_,three,bad⟩ := mem_filter.mp (inr_mem_disjSum.mp hi)
      exact conflict_size Q fit hk bad
  · intro f hf j two small
    let B := (Thin.live (conflictsOf S k j E) A).filter fun Q=>f∈Q
    have incl : H.level f j⊆B.map Function.Embedding.inr := by
      rintro (p|Q) h
      · simp [H,Nibble.Factors.level,factorModel] at h
      · simp only [H,Nibble.Factors.level,Nibble.Factors.incident,factorModel,Sum.elim_inr,id,
          mem_filter,inr_mem_disjSum,activeConflicts,mem_powerset,true_and] at h
        refine mem_map.mpr ⟨Q,?_,rfl⟩
        simp only [B,Thin.live,conflictsOf,mem_filter,mem_powerset]
        exact ⟨⟨⟨h.1.1.1.trans ae,h.2,h.1.1.2.2⟩,h.1.1.1⟩,h.1.2⟩
    by_cases three : 3≤j
    · have bound := card_le_card incl
      rw [card_map] at bound
      have same : B.card=Thin.localDegree (conflictsOf S k j E) A f := by
        unfold Thin.localDegree
        congr 1
        ext Q
        simp [B]
      exact bound.trans (same.le.trans (lev f hf j three small))
    · have empty : H.level f j=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro (p|Q) h
        · simp [H,Nibble.Factors.level,factorModel] at h
        · simp only [H,Nibble.Factors.level,Nibble.Factors.incident,factorModel,Sum.elim_inr,id,
            mem_filter,inr_mem_disjSum,activeConflicts,mem_powerset,true_and] at h
          exact three (h.2 ▸ h.1.1.2.1)
      simp [empty]

end
end BrownErdosSos.Packing
