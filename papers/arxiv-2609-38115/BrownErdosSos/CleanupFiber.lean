import BrownErdosSos.CleanupPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t k b : ℕ}

/-- At one root and one block size, more than floor((k−1)/b) pairwise
edge-disjoint blocks give exactly k edges on too few vertices. -/
theorem block_fiber {M : Finset (Graph V)} {R : Finset V} (ht : 0<t) (hk : 0<k) (hb : 0<b)
    (free : Free H (d*k+t) k) (sizeR : R.card=t-1)
    (inH : ∀B∈M,B⊆H) (size : ∀B∈M,B.card=b)
    (small : ∀B∈M,(vertices B).card<d*b+t)
    (realize : ∀B∈M,∃ S⊆B,S.card=remSize k b ∧ (vertices S).card≤d*(remSize k b)+t ∧ R⊆vertices S)
    (apart : (M : Set (Graph V)).PairwiseDisjoint id) : M.card≤(k-1)/b := by
  by_contra! many
  let a := (k-1)/b
  obtain ⟨B,hB⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
  obtain ⟨S,subB,cs,vs,root⟩ := realize B hB
  obtain ⟨K,hK,ck⟩ := exists_subset_card_eq (s:=M.erase B) (show a≤(M.erase B).card by
    rw [card_erase_of_mem hB]; dsimp [a]; omega)
  have km {C} (h : C∈K) := mem_of_mem_erase (hK h)
  have away {C} (h : C∈K) := ne_of_mem_erase (hK h)
  let X := K.biUnion id
  have cx : X.card=a*b := by
    rw [show X.card=∑ C∈K,C.card from card_biUnion (fun _ hx _ hy ne=>apart (km hx) (km hy) ne)]
    simpa [ck] using (sum_congr rfl (fun C h=>(size C (km h))) : (∑C∈K,C.card)=∑_C∈K,b)
  have dis : Disjoint X S := disjoint_left.mpr (by
    intro e he hs
    obtain ⟨C,hc,ec⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (apart (km hc) hB (away hc)) ec (subB hs))
  have rem := (remSize_spec hk hb).2.2
  have total : (X∪S).card=k := by rw [card_union_of_disjoint dis,cx,cs]; exact rem
  have within : X∪S⊆H := union_subset (biUnion_subset.mpr fun C h=>inH C (km h)) (subB.trans (inH B hB))
  have outside (C) (h : C∈K) : (vertices C\R).card≤d*b := by
    obtain ⟨S',sub,_,_,core⟩ := realize C (km h)
    have account := card_sdiff_add_card_eq_card (core.trans (vertices_mono sub))
    rw [sizeR] at account
    have v := small C (km h)
    omega
  have cover : vertices (X∪S)⊆vertices S ∪ K.biUnion (fun C=>vertices C\R) := by
    intro v hv
    obtain ⟨e,he,ve⟩ := mem_vertices.mp hv
    by_cases inR : v∈R
    · exact mem_union_left _ (root inR)
    rcases mem_union.mp he with old|part
    · obtain ⟨C,hc,ec⟩ := mem_biUnion.mp old
      exact mem_union_right _ (mem_biUnion.mpr ⟨C,hc,mem_sdiff.mpr ⟨mem_vertices.mpr ⟨e,ec,ve⟩,inR⟩⟩)
    · exact mem_union_left _ (mem_vertices.mpr ⟨e,part,ve⟩)
  have cap : (K.biUnion (fun C=>vertices C\R)).card≤a*(d*b) := by
    apply card_biUnion_le.trans
    simpa [ck] using (sum_le_sum outside : _≤∑_C∈K,d*b)
  have contra := free _ within total
  have upper := (card_le_card cover).trans (card_union_le ..)
  have arith : d*(a*b+remSize k b)=a*(d*b)+d*remSize k b := by ring
  change a*b+remSize k b=k at rem
  rw [rem] at arith
  omega

end
end BrownErdosSos
