import GraphPolyNormal.MatchingDelete
import Mathlib.Data.Nat.Factorial.BigOperators

namespace GraphPolyNormal.Match
open SimpleGraph Finset Polynomial
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}

/-- B is independent, and all possible edges from A to B are present.
The graph on A may be chosen freely. -/
structure Across (G : SimpleGraph V) (A B : Finset V) : Prop where
  disjoint : Disjoint A B
  independent : G.IsIndepSet B
  join : ∀a∈A,∀b∈B,G.Adj a b

omit [Fintype V] [DecidableEq V] in
theorem Across.mono (h : Across G A B) {C D : Finset V} (ca : C⊆A) (db : D⊆B) : Across G C D :=
  ⟨h.disjoint.mono ca db,h.independent.mono db,fun x hx y hy=>h.join x (ca hx) y (db hy)⟩

theorem on_independent (h : G.IsIndepSet B) : on G B=1 := by
  have eq : edgesOn G B=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨e,edge⟩ mem
    induction e using Sym2.inductionOn with
    | _ x y=>
      have xy : G.Adj x y := edge
      have sub := (mem_filter.mp mem).2
      exact h (sub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)))
        (sub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..))) xy.ne xy
  have only : independentSets G.lineGraph ∅ = {∅} := by
    ext M; simp [IsIndepSet]; rintro rfl; simp
  simp [on,eq,indepOn,only]

set_option maxHeartbeats 700000 in
theorem split_delete (h : Across G A B) {v : V} (hv : v∈A) :
    on G (A∪B)=on G (A.erase v∪B)+X*((∑w∈A.filter (G.Adj v),on G ((A.erase v).erase w∪B))+
       ∑w∈B,on G (A.erase v∪B.erase w)) := by
  rw [delete G (mem_union_left _ hv)]
  have vb : v∉B := Finset.disjoint_left.mp h.disjoint hv
  have er : (A∪B).erase v=A.erase v∪B := by ext x; simp; grind
  have nb : nbrs G (A∪B) v=A.filter (G.Adj v)∪B := by
    ext w; simp only [nbrs,mem_filter,mem_union]; have := h.join v hv w; tauto
  rw [er]
  apply congrArg (fun P : ℝ[X]=>on G (A.erase v∪B)+X*P)
  change ∑w∈(nbrs G (A∪B) v).attach,on G ((A.erase v∪B).erase w.val)=_
  rw [sum_attach _ (fun w=>on G ((A.erase v∪B).erase w)),nb,sum_union (h.disjoint.mono_left (filter_subset ..))]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro w hw; have wb := Finset.disjoint_left.mp h.disjoint (mem_filter.mp hw).1
    apply congrArg (on G); ext x; simp only [mem_erase,mem_union]; by_cases e : x=w <;> grind
  · apply sum_congr rfl
    intro w hw; have wa := Finset.disjoint_right.mp h.disjoint hw
    apply congrArg (on G); ext x; simp only [mem_erase,mem_union]; by_cases e : x=w <;> grind

theorem on_coeff_nonneg (G : SimpleGraph V) (S : Finset V) (k : ℕ) : 0≤(on G S).coeff k := by
  rw [on,indepOn_coeff]; positivity

theorem on_degree_le (h : Across G A B) : (on G (A∪B)).natDegree≤A.card := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [on,indepOn_coeff]
  have empty : ((family G (A∪B)).filter (fun M=>M.card=k))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro M hm
    obtain ⟨hm,size⟩ := mem_filter.mp hm
    have cover (e : ↥M) : ∃x∈A,x∈e.val.val := by
      obtain ⟨⟨edge,he⟩,em⟩ := e
      induction edge using Sym2.inductionOn with
      | _ u v =>
        have uv : G.Adj u v := he
        have live := (mem_family G |>.mp hm).1 ⟨_,he⟩ em
        rcases mem_union.mp (live _ (Sym2.mem_mk_left ..)) with ua|ub
        · exact ⟨_,ua,Sym2.mem_mk_left ..⟩
        rcases mem_union.mp (live _ (Sym2.mem_mk_right ..)) with va|vb
        · exact ⟨_,va,Sym2.mem_mk_right ..⟩
        exact (h.independent ub vb uv.ne uv).elim
    choose f sub edge using cover
    let g (e : ↥M) : ↥A := ⟨f e,sub e⟩
    have inj : Function.Injective g := by
      intro u v eq
      have same : f u=f v := congrArg Subtype.val eq
      exact Subtype.ext (mem_one G hm u.prop v.prop (edge u) (same ▸ edge v))
    have size' := Fintype.card_le_of_injective g inj
    simp only [Fintype.card_coe,size] at size'
    omega
  change (((family G (A∪B)).filter _).card:ℝ)=0
  rw [empty]; simp

end
end GraphPolyNormal.Match
