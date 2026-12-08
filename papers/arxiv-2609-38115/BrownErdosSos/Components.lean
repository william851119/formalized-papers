import BrownErdosSos.Connected

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- The t-components partition the edge family; distinct parts have
no adjacent edges and hence have disjoint t-shadows. -/
structure Components (H : Graph V) (t : ℕ) where
  parts : Finset (Graph V)
  connected : ∀ F∈parts,TConnected t F
  cover : parts.biUnion id=H
  apart : (parts : Set (Graph V)).PairwiseDisjoint id
  separate : ∀ F∈parts,∀ G∈parts,F≠G → ∀e∈F,∀p∈G,(e∩p).card<t

variable {H : Graph V} {t : ℕ}

theorem Components.subset (C : Components H t) {F} (hf : F∈C.parts) : F⊆H := by
  rw [← C.cover]
  exact subset_biUnion_of_mem id hf

theorem Components.card_sum (C : Components H t) : ∑F∈C.parts,F.card=H.card :=
  (card_biUnion C.apart).symm.trans (congrArg card C.cover)

theorem Components.shadow_apart (C : Components H t) :
    (C.parts : Set (Graph V)).PairwiseDisjoint (fun F=>shadow F t) := by
  intro F hf G hg ne
  apply disjoint_left.mpr
  intro q hq hr
  obtain ⟨e,he,qe⟩ := mem_biUnion.mp hq
  obtain ⟨p,hp,qp⟩ := mem_biUnion.mp hr
  have le := card_le_card (subset_inter (mem_powersetCard.mp qe).1 (mem_powersetCard.mp qp).1)
  exact (C.separate F hf G hg ne e he p hp).not_ge ((mem_powersetCard.mp qe).2 ▸ le)

/-- Finite connected components constructed by removing a maximal
connected subfamily and recurring on the unused edges. -/
theorem exists_components (H : Graph V) (t : ℕ) : Nonempty (Components H t) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl|⟨e,eh⟩
    · exact ⟨⟨∅,by simp,by simp,by simp,by simp⟩⟩
    let candidates := H.powerset.filter (TConnected t)
    have start : {e}∈candidates := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr eh),.one e⟩
    obtain ⟨F,hf,maximal⟩ := candidates.exists_max_image card ⟨_,start⟩
    obtain ⟨mem,conn⟩ := mem_filter.mp hf
    have fh := mem_powerset.mp mem
    obtain ⟨p,hp⟩ := conn.nonempty
    have smaller : H\F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq=>(mem_sdiff.mp (eq ▸ fh hp)).2 hp⟩
    obtain ⟨C⟩ := ih _ smaller
    have absent : F∉C.parts := fun h=>(mem_sdiff.mp (C.subset h hp)).2 hp
    have diff {B} (b : B∈C.parts) : Disjoint F B :=
      disjoint_left.mpr fun _ hx hy=>(mem_sdiff.mp (C.subset b hy)).2 hx
    have sep {a b} (ha : a∈F) (hb : b∈H\F) : (b∩a).card<t := by
      by_contra! near
      obtain ⟨bh,bf⟩ := mem_sdiff.mp hb
      have le := maximal (insert b F) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset bh fh),
        conn.attach ha bf near⟩)
      rw [card_insert_of_notMem bf] at le
      omega
    refine ⟨⟨insert F C.parts,?_,?_,?_,?_⟩⟩
    · intro B member
      rcases mem_insert.mp member with rfl|hb
      · exact conn
      · exact C.connected _ hb
    · simp [biUnion_insert,C.cover,union_sdiff_of_subset fh]
    · intro x hx y hy ne
      change x∈insert F C.parts at hx
      change y∈insert F C.parts at hy
      rcases mem_insert.mp hx with rfl|hx
      · exact diff (mem_of_mem_insert_of_ne hy ne.symm)
      rcases mem_insert.mp hy with rfl|hy
      · exact (diff hx).symm
      · exact C.apart hx hy ne
    · intro B hb D hd ne a ha b hb'
      rcases mem_insert.mp hb with rfl|hb
      · simpa [inter_comm] using sep ha (C.subset (mem_of_mem_insert_of_ne hd ne.symm) hb')
      rcases mem_insert.mp hd with rfl|hd
      · exact sep hb' (C.subset hb ha)
      · exact C.separate B hb D hd ne a ha b hb'

end
end BrownErdosSos
