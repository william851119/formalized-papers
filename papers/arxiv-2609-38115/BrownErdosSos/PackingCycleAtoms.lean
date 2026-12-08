import BrownErdosSos.PackingTightUnions
import BrownErdosSos.IncidenceCycle

namespace BrownErdosSos.Packing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ} {S : Seed V r t}

abbrev LocalFactor (V W : Type*) := Finset W ⊕ Family V W

def Inc (S : Seed V r t) (k : ℕ) (A : Family V W) (f : V ↪ W) : LocalFactor V W→Prop
  | .inl p => f∈A ∧ p∈relabel f S.J
  | .inr C => f∈C ∧ C⊆A ∧ 3≤C.card ∧ minimalConflict S k C

def view (S : Seed V r t) (k : ℕ) (A : Family V W) := incidenceGraph (Inc S k A)

theorem inc_member {A : Family V W} {f i} (h : Inc S k A f i) : f∈A := by
  cases i with
  | inl => exact h.1
  | inr => exact h.2.1 h.1

theorem inc_mono {A B : Family V W} (inc : A⊆B) {f i} (h : Inc S k A f i) : Inc S k B f i := by
  cases i with
  | inl => exact ⟨inc h.1,h.2⟩
  | inr => exact ⟨h.1,h.2.1.trans inc,h.2.2⟩

theorem reserved_data {p : Finset W} {f : V↪W} (h : p∈relabel f S.J) :
    p⊆supportOf f ∧ p.card=t := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp h
  exact ⟨map_subset_map.mpr (subset_univ _),(card_map (s:=x) f).trans (S.uniformJ x hx)⟩

theorem reserved_in_labels {A : Family V W} {f} (hf : f∈A) {p}
    (member : p∈relabel f S.J) : p⊆labels A :=
  fun _ h=>mem_biUnion.mpr ⟨f,hf,(reserved_data member).1 h⟩

theorem resource_pair_tree {f g : V↪W} (ne : f≠g) {p : Finset W} (a : p∈relabel f S.J)
    (b : p∈relabel g S.J) (sp : Spread t {f,g}) (tm : t≤Fintype.card V) :
    TreeSize t {f,g} ∧ supportOf f∩supportOf g=p := by
  obtain ⟨pf,pc⟩ := reserved_data a
  have inc : p⊆supportOf f∩supportOf g := subset_inter pf (reserved_data b).1
  have low := sp {f,g} Subset.rfl (insert_nonempty ..)
  have count := card_union_add_card_inter (supportOf f) (supportOf g)
  have m (z : V↪W) : (supportOf z).card=Fintype.card V := by simp [supportOf]
  have same : labels {f,g}=supportOf f∪supportOf g := by simp [labels]
  have le := card_le_card inc
  rw [pc] at le
  rw [same,card_pair ne] at low
  rw [m,m] at count
  refine ⟨?_,(eq_of_subset_of_card_le inc (by omega)).symm⟩
  unfold TreeSize
  rw [same,card_pair ne]
  omega

/-- Witness for one step of an incidence path. -/
inductive Atom (S : Seed V r t) (k : ℕ) : Family V W→Prop
  | pair {f g : V↪W} (ne : f≠g) {p : Finset W} (a : p∈relabel f S.J) (b : p∈relabel g S.J) : Atom S k {f,g}
  | conflict {C : Family V W} (bad : minimalConflict S k C) (large : 3≤C.card) : Atom S k C

theorem Atom.tree {C : Family V W} (atom : Atom S k C) (sp : Spread t C) (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) : TreeSize t C := by
  cases atom with
  | pair ne a b => exact (resource_pair_tree ne a b sp (copy_dimension S fit)).1
  | conflict bad n => exact (conflict_tree fit ht strict bad n sp).1

theorem Atom.proper {C : Family V W} (atom : Atom S k C) (sp : Spread t C) (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) : ∀Q⊂C,2≤Q.card→¬TreeSize t Q := by
  cases atom with
  | pair ne a b =>
    intro Q sub two _
    have h := card_lt_card sub
    rw [card_pair ne] at h
    omega
  | conflict bad n => exact (conflict_tree fit ht strict bad n sp).2

omit [Fintype V] in
private theorem forest_one_factor {R : (V↪W)→LocalFactor V W→Prop}
    (one : ∃c,∀ f g i,f≠g→R f i→R g i→i=c) : (incidenceGraph R).IsAcyclic := by
  by_contra! fail
  obtain ⟨z,hz,cycle⟩ := exists_incidenceCycle_of_not_acyclic fail
  letI : NeZero z := ⟨by omega⟩
  obtain ⟨Q⟩ := cycle
  obtain ⟨c,unique⟩ := one
  have different (i : Fin z) : i+1≠i := by
    intro eq
    have one : 1=(0 : Fin z) := by simpa using add_left_cancel (a:=i) (show i+1=i+0 by simpa using eq)
    have val := congrArg Fin.val one
    simp at val
    omega
  have con (i : Fin z) : Q.mark (i+1)=c :=
    unique _ _ _ (fun eq=>different i (Q.row.injective eq).symm) (Q.outgoing i) (Q.incoming (i+1))
  have d : (0:Fin z)+1+1≠0+1 := different _
  exact d (Q.mark.injective ((con ((0:Fin z)+1)).trans (con 0).symm))

theorem singleton_forest (S : Seed V r t) (k : ℕ) (f : V↪W) :
    (view S k {f}).IsAcyclic := by
  apply forest_one_factor
  refine ⟨.inl ∅,?_⟩
  intro x y i ne hx hy
  exact (ne ((mem_singleton.mp (inc_member hx)).trans (mem_singleton.mp (inc_member hy)).symm)).elim

theorem Atom.forest {C : Family V W} (atom : Atom S k C) (sp : Spread t C) (fit : t≤r) :
    (view S k C).IsAcyclic := by
  apply forest_one_factor
  cases atom with
  | @pair f g ne p a b =>
    obtain ⟨_,common⟩ := resource_pair_tree ne a b sp (copy_dimension S fit)
    refine ⟨.inl p,?_⟩
    intro x y i diff hx hy
    cases i with
    | inl q =>
      have c : q⊆supportOf f∩supportOf g := by
        obtain ⟨mx,resx⟩ := hx
        obtain ⟨my,resy⟩ := hy
        simp only [mem_insert,mem_singleton] at mx my
        rcases mx with rfl|rfl <;> rcases my with rfl|rfl
        · exact (diff rfl).elim
        · exact subset_inter (reserved_data resx).1 (reserved_data resy).1
        · exact subset_inter (reserved_data resy).1 (reserved_data resx).1
        · exact (diff rfl).elim
      rw [common] at c
      exact congrArg Sum.inl (eq_of_subset_of_card_le c (by rw [(reserved_data a).2,(reserved_data hx.2).2]))
    | inr q =>
      have bound := card_le_card hx.2.1
      rw [card_pair ne] at bound
      have low := hx.2.2.1
      omega
  | @conflict C bad large =>
    refine ⟨.inr C,?_⟩
    intro x y i diff hx hy
    cases i with
    | inl p => exact (disjoint_left.mp ((minimal_mixed bad large).1 hx.1 hy.1 diff) hx.2 hy.2).elim
    | inr q =>
      have eq : q=C := by
        by_contra ne
        exact bad.2 q (Finset.ssubset_iff_subset_ne.mpr ⟨hx.2.1,ne⟩) hx.2.2.2.1
      exact congrArg Sum.inr eq

end
end BrownErdosSos.Packing
