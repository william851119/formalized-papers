import BrownErdosSos.PackingConflicts

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ}

/-- A copy is induced by the fixed red/blue coloring of all t-sets on its support.
Only the blue t-sets are vertices of the auxiliary matching hypergraph. -/
def Admissible (S : Seed V r t) (blue : Graph W) (f : V ↪ W) :=
  ∀ p : Finset W,p⊆supportOf f → p.card=t → (p∈relabel f S.J ↔ p∈blue)

omit [Fintype V] in
theorem map_subset_lift {f : V ↪ W} {p : Finset W} {T : Finset V} (sub : p⊆T.map f) :
    ∃ Q⊆T,Q.map f=p := by
  let Q := T.filter (fun x=>f x∈p)
  refine ⟨Q,filter_subset ..,?_⟩
  ext y
  constructor
  · intro hx
    obtain ⟨x,hQ,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hQ).2
  · intro mem
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (sub mem)
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,mem⟩,rfl⟩

theorem support_contains {S : Seed V r t} {f : V ↪ W} {A : Graph W} (sub : A⊆relabel f S.E) :
    vertices A⊆supportOf f := by
  have h := vertices_mono sub
  rwa [vertices_relabel,S.spanning] at h

theorem tight_reserved {S : Seed V r t} (girth : GirthAbove S (k/2)) {f : V ↪ W}
    {A : Graph W} (sub : A⊆relabel f S.E) (tight : Tight A (r-t) t) (small : A.card≤k/2)
    {p : Finset W} (pt : p.card=t) (inside : p⊆vertices A) : p∈relabel f S.J := by
  obtain ⟨T,subT,rfl⟩ := subset_relabel sub
  rw [vertices_relabel] at inside
  obtain ⟨q,qs,rfl⟩ := map_subset_lift inside
  rw [card_map] at pt
  apply mem_map.mpr
  refine ⟨q,?_,rfl⟩
  by_contra notin
  have res := (lt_mu_iff ..).mp (girth q pt notin) T subT
  have tightT : Tight T (r-t) t := by
    refine ⟨card_pos.mp (by simpa using (card_pos.mpr tight.1)),?_⟩
    simpa [vertices_relabel] using tight.2
  exact (res tightT qs).not_ge (by simpa using small)

theorem piece_minimum {S : Seed V r t} (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) {f : V ↪ W} {A : Graph W}
    (sub : A⊆relabel f S.E) (nz : A.Nonempty) (small : A.card<k) :
    (r-t)*A.card+t≤(vertices A).card := by
  by_cases one : A.card=1
  · obtain ⟨e,rfl⟩ := card_eq_one.mp one
    have h : e.card=r := uniform_relabel f S.uniformE e (sub (mem_singleton_self _))
    simp [vertices,h,Nat.sub_add_cancel fit]
  · have low : 2≤A.card := by have := card_pos.mpr nz; omega
    have sparse := (strict_relabel f strict).2 A.card low small A sub rfl
    omega

private theorem common_not_reserved {S : Seed V r t} {f g : V ↪ W} {blue : Graph W}
    (af : Admissible S blue f) (ag : Admissible S blue g) (matching : Disjoint (relabel f S.J) (relabel g S.J))
    {p : Finset W} (pf : p⊆supportOf f) (pg : p⊆supportOf g) (size : p.card=t) :
    p∉relabel f S.J ∧ p∉relabel g S.J := by
  have eq := (af p pf size).trans (ag p pg size).symm
  exact ⟨fun h=>Finset.disjoint_left.mp matching h (eq.mp h),fun h=>Finset.disjoint_left.mp matching (eq.mpr h) h⟩

/-- The two-copy conflict estimate of [14, Claim 2]. When the supports overlap in
at most t vertices, tightness of a mixed configuration forces both contributions
to attain their minimum vertex counts. Girth excludes their common t-set. -/
theorem two_copy_overlap {S : Seed V r t} (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k)
    (girth : GirthAbove S (k/2)) {f g : V ↪ W} {blue : Graph W}
    (af : Admissible S blue f) (ag : Admissible S blue g) (matching : Disjoint (relabel f S.J) (relabel g S.J))
    {A B : Graph W} (inA : A⊆relabel f S.E) (inB : B⊆relabel g S.E) (nzA : A.Nonempty) (nzB : B.Nonempty)
    (small : A.card+B.card≤k) (tight : (vertices A∪vertices B).card≤(r-t)*(A.card+B.card)+t) :
    t<((supportOf f)∩(supportOf g)).card := by
  by_contra! short
  let T := vertices A∩vertices B
  have sa := support_contains inA
  have sb := support_contains inB
  have upper : T.card≤t := (card_le_card (inter_subset_inter sa sb)).trans short
  have nz1 := card_pos.mpr nzA
  have nz2 := card_pos.mpr nzB
  have hA := piece_minimum fit ht strict inA nzA (by omega)
  have hB := piece_minimum fit ht strict inB nzB (by omega)
  have sum := card_union_add_card_inter (vertices A) (vertices B)
  change (vertices A∪vertices B).card+T.card=_ at sum
  rw [Nat.mul_add] at tight
  have size : T.card=t := by omega
  have excluded := common_not_reserved af ag matching (inter_subset_left.trans sa) (inter_subset_right.trans sb) size
  by_cases aSmall : A.card≤k/2
  · exact excluded.1 (tight_reserved girth inA ⟨nzA,by omega⟩ aSmall size inter_subset_left)
  · exact excluded.2 (tight_reserved girth inB ⟨nzB,by omega⟩ (by omega) size inter_subset_right)

end
end BrownErdosSos.Packing
