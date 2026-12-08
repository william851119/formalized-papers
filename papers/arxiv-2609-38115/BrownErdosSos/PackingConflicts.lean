import BrownErdosSos.PackingCopies
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ}

def combined (E : Graph V) (M : Finset (V ↪ W)) : Graph W := M.biUnion (fun f=>relabel f E)
def Matches (S : Seed V r t) (M : Finset (V ↪ W)) :=
  (M : Set (V ↪ W)).Pairwise (fun f g=>Disjoint (relabel f S.J) (relabel g S.J))

/-- A tight configuration that uses edges from different copies. -/
def Mixed (S : Seed V r t) (k : ℕ) (M : Finset (V ↪ W)) := ∃ A⊆combined S.E M,
  2≤A.card ∧ A.card≤k ∧ Tight A (r-t) t ∧ ∀ f∈M,¬A⊆relabel f S.E

def supportOf (f : V ↪ W) : Finset W := univ.map f
def LargePair (t : ℕ) (M : Finset (V ↪ W)) :=
  ∃ f∈M,∃ g∈M,f≠g ∧ t<((supportOf f)∩(supportOf g)).card

def conflict (S : Seed V r t) (k : ℕ) (M : Finset (V ↪ W)) :=
  (Matches S M ∧ Mixed S k M) ∨ LargePair t M

def minimalConflict (S : Seed V r t) (k : ℕ) (M : Finset (V ↪ W)) :=
  conflict S k M ∧ ∀ Q⊂M,¬conflict S k Q

theorem no_conflict_of_minimal {S : Seed V r t} {M : Finset (V ↪ W)}
    (clean : ∀Q⊆M,¬minimalConflict S k Q) : ∀Q⊆M,¬conflict S k Q := by
  intro Q sub bad
  let C := Q.powerset.filter (conflict S k)
  have hit : Q∈C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩
  obtain ⟨T,hT,small⟩ := exists_min_image C card ⟨_,hit⟩
  have TQ := mem_powerset.mp (mem_filter.mp hT).1
  apply clean T (TQ.trans sub)
  refine ⟨(mem_filter.mp hT).2,fun U strict h=>?_⟩
  exact (card_lt_card strict).not_ge (small U (mem_filter.mpr ⟨mem_powerset.mpr (strict.subset.trans TQ),h⟩))

omit [Fintype V] in
theorem combined_uniform {E : Graph V} {a : ℕ} (uf : Uniform E a) (M : Finset (V ↪ W)) :
    Uniform (combined E M) a := by
  intro e he
  obtain ⟨f,_,h⟩ := mem_biUnion.mp he
  exact uniform_relabel f uf e h

theorem combined_edges (S : Seed V r t) (fit : t≤r) (M : Finset (V ↪ W)) (match' : Matches S M) :
    (combined S.E M).card=M.card*S.E.card := by
  unfold combined
  rw [card_biUnion (fun f hf g hg ne=>edge_disjoint S fit f g (match' hf hg ne))]
  simp

theorem combined_reserved (S : Seed V r t) (M : Finset (V ↪ W)) (match' : Matches S M) :
    (combined S.J M).card=M.card*S.J.card := by
  unfold combined
  rw [card_biUnion match']
  simp

theorem one_copy_of_tight {S : Seed V r t} {M : Finset (V ↪ W)} (match' : Matches S M)
    (clean : ∀ Q⊆M,¬minimalConflict S k Q) {A : Graph W} (sub : A⊆combined S.E M)
    (low : 2≤A.card) (high : A.card≤k) (small : Tight A (r-t) t) :
    ∃ f∈M,A⊆relabel f S.E := by
  by_contra! none
  exact no_conflict_of_minimal clean M Subset.rfl (Or.inl ⟨match',A,sub,low,high,small,none⟩)

/-- Step 6 of the packing theorem: mixed tight configurations are forbidden even
at smaller sizes. A configuration inside one copy inherits the seed's freeness. -/
theorem combined_strict {S : Seed V r t} (free : StrictFree S.E (r-t) t k)
    (ht : 0<t) (hk : 2≤k) {M : Finset (V ↪ W)} (match' : Matches S M)
    (clean : ∀ Q⊆M,¬minimalConflict S k Q) : StrictFree (combined S.E M) (r-t) t k := by
  constructor
  · intro A sub count
    by_contra! small
    obtain ⟨f,_,within⟩ := one_copy_of_tight match' clean sub (count ▸ hk) count.le
      ⟨card_pos.mp (by omega),count ▸ small⟩
    exact small.not_gt ((strict_relabel f free).1 A within count)
  · intro a low high A sub cnt
    by_contra! small
    have tight : Tight A (r-t) t := ⟨card_pos.mp (by omega),cnt ▸ (show (vertices A).card≤(r-t)*a+t by omega)⟩
    obtain ⟨f,_,within⟩ := one_copy_of_tight match' clean sub (cnt ▸ low) (cnt.trans_lt high).le tight
    exact small.not_gt ((strict_relabel f free).2 a low high A within cnt)

theorem finite_packing_bound {S : Seed V r t} (fit : t≤r) (ht : 0<t) (hk : 2≤k)
    (free : StrictFree S.E (r-t) t k) {n : ℕ} (M : Finset (V ↪ Fin n)) (match' : Matches S M)
    (clean : ∀ Q⊆M,¬minimalConflict S k Q) :
    S.ratio*((combined S.J M).card:ℝ)≤xi r t k n := by
  have positive : 0<S.J.card := card_pos.mpr (has_reserved S fit)
  have bound := le_maximum (admit:=fun H=>StrictFree H (r-t) t k) (combined S.E M)
    (combined_uniform S.uniformE M) (combined_strict free ht hk match' clean)
  change (combined S.E M).card≤xi r t k n at bound
  rw [combined_edges S fit M match'] at bound
  rw [combined_reserved S M match',Seed.ratio]
  push_cast
  have nz : (S.J.card:ℝ)≠0 := by exact_mod_cast positive.ne'
  calc (S.E.card:ℝ)/S.J.card*(M.card*S.J.card) = (M.card:ℝ)*S.E.card := by field_simp
       _ ≤ _ := by exact_mod_cast bound

end
end BrownErdosSos.Packing
