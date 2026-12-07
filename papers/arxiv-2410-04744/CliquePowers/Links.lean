import CliquePowers.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace CliquePowers

open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The link at s, represented on the original vertex set with s removed from every edge. -/
def link (F : Finset (Finset V)) (s : Finset V) : Finset (Finset V) :=
  (F.filter (s ⊆ ·)).image (· \ s)

omit [Fintype V] in
theorem link_card (F : Finset (Finset V)) (s : Finset V) :
    (link F s).card = codegree F s := by
  apply card_image_of_injOn
  intro e he f hf h
  simpa only [sdiff_union_of_subset (mem_filter.mp he).2,
    sdiff_union_of_subset (mem_filter.mp hf).2] using congrArg (· ∪ s) h

omit [Fintype V] in
theorem link_uniform {F : Finset (Finset V)} {r : ℕ} (h : Uniform F r) (s : Finset V) :
    Uniform (link F s) (r-s.card) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hsa⟩ := mem_filter.mp ha
  rw [card_sdiff_of_subset hsa,h a ha]

theorem hyperCliques_uniform (F : Finset (Finset V)) (r t : ℕ) :
    Uniform (hyperCliques F r t) t :=
  fun _ hs => mem_powersetCard_univ.mp (mem_filter.mp hs).1

/-- A t-clique through s gives only valid edges in the (r−j)-uniform link of s. -/
theorem link_faces (F : Finset (Finset V)) (s : Finset V) {r t : ℕ} (hr : s.card≤r)
    {w : Finset V} (hw : w∈link (hyperCliques F r t) s) :
    w.powersetCard (r-s.card) ⊆ link F s := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨ha,hsa⟩ := mem_filter.mp ha
  intro e he
  obtain ⟨hea,hcard⟩ := mem_powersetCard.mp he
  have hdis : Disjoint e s := disjoint_of_subset_left hea disjoint_sdiff_self_left
  have hae : e∪s∈a.powersetCard r := mem_powersetCard.mpr
    ⟨union_subset (hea.trans sdiff_subset) hsa,by rw [card_union_of_disjoint hdis,hcard]; omega⟩
  exact mem_image.mpr ⟨e∪s,mem_filter.mpr ⟨(mem_filter.mp ha).2 hae,subset_union_right⟩,
    by simp [union_sdiff_distrib,sdiff_eq_self_of_disjoint hdis]⟩

/-- Summing over all j-subsets counts every t-clique exactly choose(t,j) times. -/
theorem sum_through_subsets (C : Finset (Finset V)) {t : ℕ} (h : Uniform C t) (j : ℕ) :
    ∑ s ∈ (univ : Finset V).powersetCard j, codegree C s = C.card*t.choose j := by
  let J := (univ : Finset V).powersetCard j
  calc
    _ = ∑ a ∈ C, (J.bipartiteBelow (fun s a => s ⊆ a) a).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = _ := by
      apply sum_const_nat
      intro a ha
      have eq : J.bipartiteBelow (fun s a => s ⊆ a) a = a.powersetCard j := by
        ext s
        simp [J,mem_powersetCard, and_comm]
      rw [eq,card_powersetCard,h a ha]

end
end CliquePowers
