import BrownErdosSos.PackingOverlap

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ} {S : Seed V r t} {M : Finset (V ↪ W)}

theorem matches_mono (m : Matches S M) {Q : Finset (V ↪ W)} (sub : Q⊆M) : Matches S Q :=
  fun _ hf _ hg h=>m (sub hf) (sub hg) h

def portion (A : Graph W) (S : Seed V r t) (f : V ↪ W) := A∩relabel f S.E
def slice (A : Graph W) (S : Seed V r t) (Q : Finset (V ↪ W)) :=
  Q.biUnion (portion A S)

theorem slice_eq (A : Graph W) (S : Seed V r t) (Q : Finset (V ↪ W)) :
    slice A S Q = A∩combined S.E Q := by
  ext e
  simp [slice,portion,combined]
  grind

theorem slice_card (A : Graph W) (S : Seed V r t) {Q : Finset (V ↪ W)} (match' : Matches S Q) (fit : t≤r) :
    (slice A S Q).card = ∑f∈Q,(portion A S f).card := by
  apply card_biUnion
  intro f hf g hg ne
  exact (edge_disjoint S fit f g (match' hf hg ne)).mono inter_subset_right inter_subset_right

theorem all_contribute (min' : minimalConflict S k M) (match' : Matches S M) {A : Graph W}
    (sub : A⊆combined S.E M) (low : 2≤A.card) (high : A.card≤k) (tight : Tight A (r-t) t)
    (mixed : ∀f∈M,¬A⊆relabel f S.E) :
    ∀ f∈M,(portion A S f).Nonempty := by
  intro f hf
  by_contra! empty
  have sub' : A⊆combined S.E (M.erase f) := by
    intro e he
    obtain ⟨g,hg,eg⟩ := mem_biUnion.mp (sub he)
    have ne : g≠f := by
      intro eq
      subst g
      have hit : e∈portion A S f := mem_inter.mpr ⟨he,eg⟩
      simp only [empty,notMem_empty] at hit
    exact mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨ne,hg⟩,eg⟩
  exact min'.2 _ (erase_ssubset hf) (Or.inl ⟨matches_mono match' (erase_subset ..),
    A,sub',low,high,tight,fun g hg=>mixed _ (mem_of_mem_erase hg)⟩)

theorem partial_mixed (fit : t≤r) (match' : Matches S M) (A : Graph W)
    (alive : ∀f∈M,(portion A S f).Nonempty)
    {Q : Finset (V ↪ W)} (sub : Q⊆M) (two : 2≤Q.card) :
    ∀ f∈Q,¬slice A S Q⊆relabel f S.E := by
  intro f hf within
  have epos : (Q.erase f).Nonempty := card_pos.mp (by rw [card_erase_of_mem hf]; omega)
  obtain ⟨g,hg⟩ := epos
  obtain ⟨gf,gQ⟩ := mem_erase.mp hg
  obtain ⟨e,he⟩ := alive g (sub gQ)
  exact Finset.disjoint_left.mp (edge_disjoint S fit g f (match' (sub gQ) (sub hf) gf))
    (mem_inter.mp he).2 (within (mem_biUnion.mpr ⟨g,gQ,he⟩))

theorem enough_edges (A : Graph W) (fit : t≤r) {Q : Finset (V ↪ W)} (match' : Matches S Q)
    (alive : ∀f∈Q,(portion A S f).Nonempty) : Q.card≤(slice A S Q).card := by
  rw [slice_card _ _ match' fit]
  calc Q.card = ∑_f∈Q,1 := by simp
       _ ≤ _ := sum_le_sum (fun f hf=>card_pos.mpr (alive f hf))

theorem multi_prefix_minimum (fit : t≤r) {A : Graph W} (match' : Matches S M) (min' : minimalConflict S k M)
    (high : A.card≤k) (alive : ∀f∈M,(portion A S f).Nonempty)
    {Q : Finset (V ↪ W)} (proper : Q⊂M) (two : 2≤Q.card) :
    (r-t)*(slice A S Q).card+t < (vertices (slice A S Q)).card := by
  by_contra! small
  have incl : slice A S Q⊆A := by rw [slice_eq]; exact inter_subset_left
  have ins : slice A S Q⊆combined S.E Q := by rw [slice_eq]; exact inter_subset_right
  have m := matches_mono match' proper.subset
  have low := two.trans (enough_edges A fit m (fun f hf=>alive f (proper.subset hf)))
  exact min'.2 Q proper (Or.inl ⟨m,slice A S Q,ins,low,(card_le_card incl).trans high,
    ⟨card_pos.mp (by omega),small⟩,partial_mixed fit match' A alive proper.subset two⟩)

theorem minimal_mixed (min' : minimalConflict S k M) (three : 3≤M.card) :
    Matches S M ∧ Mixed S k M := by
  rcases min'.1 with mixed|⟨f,hf,g,hg,ne,large⟩
  · exact mixed
  exfalso
  have sub : {f,g}⊆M := insert_subset hf (singleton_subset_iff.mpr hg)
  have lt : ({f,g} : Finset (V ↪ W)).card<M.card := by simp [ne]; omega
  exact min'.2 {f,g} (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq=>lt.ne (congrArg card eq)⟩)
    (Or.inr ⟨f,by simp,g,by simp,ne,large⟩)

end
end BrownErdosSos.Packing
