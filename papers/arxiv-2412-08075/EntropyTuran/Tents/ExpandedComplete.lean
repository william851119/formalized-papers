import EntropyTuran.Tents.ExpandedPattern
import EntropyTuran.Tents.FamilyBound

namespace EntropyTuran.Tents.Expanded
open CliquePowers Extremal Finset Function
open scoped Classical
noncomputable section
variable {s r k : ℕ}

private theorem pair_generated (sr : s≤r) {a b : Fin (r+1)} (ne : a≠b) :
    generated (facets s r) {a,b} := by
  let C := initial s (r+1)
  have both {F : Finset (Fin (r+1))} (ha : a∈F) (hb : b∈F) : {a,b}⊆F :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have side (v : Fin (r+1)) (out : v∉C) : insert v C∈facets s r :=
    mem_union_left _ (mem_image_of_mem _ (mem_compl.mpr out))
  by_cases ha : a∈C
  · by_cases hb : b∈C
    · let v : Fin (r+1) := ⟨r,by omega⟩
      have out : v∉C := fun h=>sr.not_gt (mem_initial.mp h)
      exact ⟨_,side v out,both (mem_insert_of_mem ha) (mem_insert_of_mem hb)⟩
    · exact ⟨_,side b hb,both (mem_insert_of_mem ha) (mem_insert_self ..)⟩
  · by_cases hb : b∈C
    · exact ⟨_,side a ha,both (mem_insert_self ..) (mem_insert_of_mem hb)⟩
    · refine ⟨{a,b},mem_union_right _ (mem_powersetCard.mpr ⟨?_,card_pair ne⟩),Subset.rfl⟩
      exact both (mem_compl.mpr ha) (mem_compl.mpr hb)

/-- A homomorphism of the forbidden pattern must be injective on its r+1
original vertices, since every pair lies in a partial face. -/
theorem complete_free (hs : 0<s) (sk : s<k) (kr : k≤r) :
    ¬Hom (pattern s r k) (completeEdges r k) := by
  rintro ⟨f,maps⟩
  let g (v : Fin (r+1)) := f (.inl v)
  have part := (proposition6_2 (facets_size hs sk kr) (complete_uniform r k) g).mpr ⟨f,fun _=>rfl,maps⟩
  have inj : Injective g := by
    intro a b eq
    by_contra ne
    exact ne ((part _ (pair_generated (sk.le.trans kr) ne)).1 (by simp) (by simp) eq)
  have sizes := Fintype.card_le_of_injective g inj
  simp at sizes

end
end EntropyTuran.Tents.Expanded
