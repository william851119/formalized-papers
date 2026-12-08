import BrownErdosSos.AlteredCounts
import BrownErdosSos.ConflictDeletion

namespace BrownErdosSos.Alteration
open Finset Packing
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N r t a b : ℕ}

/-- Partition a subgraph of surviving copies by the copies it meets. The
parts are expressed on the old vertex set, as required by each conflict code. -/
theorem mixed_parts (S : Seed V r t) (M : Finset (Transversal V N))
    (apart : ∀ {f g : M},f≠g→Disjoint (relabel (intoGround M f) S.E) (relabel (intoGround M g) S.E))
    (H : Graph (ground M)) (sub : H⊆copies M S.E) (live : H.Nonempty)
    (many : ¬∃f : M,H⊆relabel (intoGround M f) S.E) :
    ∃q,2≤q ∧ q≤H.card ∧ ∃(F : Fin q→Transversal V N) (D : Fin q→Graph V),
      Function.Injective F ∧ (∀i,F i∈M) ∧ (∀i,D i⊆S.E ∧ (D i).Nonempty) ∧
      unionParts F D=relabel (inclusion M) H := by
  classical
  let old (f : M) := S.E.filter fun e=>e.map (intoGround M f)∈H
  let active := univ.filter fun f : M=>(old f).Nonempty
  have owner (z : Finset (ground M)) (hz : z∈H) : ∃f∈active,∃e∈old f,e.map (intoGround M f)=z := by
    obtain ⟨f,hf⟩ := (copies_mem ..).mp (sub hz)
    obtain ⟨e,mem,eq⟩ := mem_map.mp hf
    change e.map (intoGround M f)=z at eq
    have he : e∈old f := mem_filter.mpr ⟨mem,eq ▸ hz⟩
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,e,he⟩,e,he,eq⟩
  have activeNZ : active.Nonempty := by
    obtain ⟨z,hz⟩ := live
    obtain ⟨f,hf,_⟩ := owner z hz
    exact ⟨f,hf⟩
  have two : 2≤active.card := by
    by_contra! small
    have positive := card_pos.mpr activeNZ
    obtain ⟨f,only⟩ := card_eq_one.mp (by omega : active.card=1)
    apply many
    refine ⟨f,?_⟩
    intro z hz
    obtain ⟨g,hg,e,mem,eq⟩ := owner z hz
    rw [only,mem_singleton] at hg
    subst g
    exact mem_map.mpr ⟨e,(mem_filter.mp mem).1,eq⟩
  have nz (f : active) : (old f.val).Nonempty := (mem_filter.mp f.prop).2
  let rep (f : active) := (nz f).choose
  have chosen (f : active) : rep f∈old f.val := (nz f).choose_spec
  let slot (f : active) : H :=
    ⟨(rep f).map (intoGround M f.val),(mem_filter.mp (chosen f)).2⟩
  have belongs (f : active) : (slot f).val∈relabel (intoGround M f.val) S.E :=
    mem_map.mpr ⟨rep f,(mem_filter.mp (chosen f)).1,rfl⟩
  have distinct : Function.Injective slot := by
    intro f g eq
    by_contra ne
    have dis := apart (show f.val≠g.val from fun e=>ne (Subtype.ext e))
    exact disjoint_left.mp dis (belongs f) (eq ▸ belongs g)
  have cap : active.card≤H.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective slot distinct
  let index : Fin active.card ≃ active := (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm
  let F (i : Fin active.card) := (index i).val.val
  let D (i : Fin active.card) := old (index i).val
  refine ⟨active.card,two,cap,F,D,fun _ _ eq=>index.injective (Subtype.ext (Subtype.ext eq)),
    fun i=>(index i).val.prop,fun i=>⟨filter_subset ..,nz _⟩,?_⟩
  ext w
  constructor
  · intro mem
    obtain ⟨i,_,hw⟩ := mem_biUnion.mp mem
    obtain ⟨e,he,eq⟩ := mem_map.mp hw
    refine mem_map.mpr ⟨e.map (intoGround M (index i).val),(mem_filter.mp he).2,?_⟩
    exact (lift_image M (index i).val e).trans eq
  · intro mem
    obtain ⟨z,hz,rfl⟩ := mem_map.mp mem
    obtain ⟨f,hf,e,he,eq⟩ := owner z hz
    let i := index.symm ⟨f,hf⟩
    have key : (index i).val=f := congrArg Subtype.val (index.apply_symm_apply _)
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨e,?_,?_⟩⟩
    · simpa only [D,key] using he
    · change e.map (embed (index i).val.val)=z.map (inclusion M)
      rw [key,←eq,lift_image]

end
end BrownErdosSos.Alteration
