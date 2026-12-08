import GraphPolyNormal.Components
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace GraphPolyNormal
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Equivalently, no vertex has three mutually nonadjacent neighbors. -/
def ClawFree (G : SimpleGraph V) := ∀v (A : Finset V),G.IsIndepSet A → (∀w∈A,G.Adj v w) → A.card≤2

omit [DecidableEq V] in
theorem lineGraph_clawFree (G : SimpleGraph V) : ClawFree G.lineGraph := by
  classical
  intro e A ind adj
  let f (x : ↥A) := ((lineGraph_adj_iff_exists.mp (adj x.val x.prop)).2).choose
  have spec (x : ↥A) : f x∈e.val ∧ f x∈x.val.val := ((lineGraph_adj_iff_exists.mp (adj x.val x.prop)).2).choose_spec
  let toEnd (x : ↥A) : ↥e.val.toFinset := ⟨f x,Sym2.mem_toFinset.mpr (spec x).1⟩
  have inject : Function.Injective toEnd := by
    intro x y eq
    have same : f x=f y := congrArg Subtype.val eq
    by_contra ne
    have diff : x.val≠y.val := fun h=>ne (Subtype.ext h)
    exact ind x.prop y.prop diff ((lineGraph_adj_iff_exists).mpr ⟨diff,f x,(spec x).2,same ▸ (spec y).2⟩)
  have bound := Fintype.card_le_of_injective toEnd inject
  simp only [Fintype.card_coe] at bound
  refine bound.trans ?_
  obtain ⟨e,_⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b => simpa only [Sym2.toFinset_mk_eq] using (card_le_two (a:=a) (b:=b))

namespace Indep

/-- In a connected induced bipartite subgraph of a claw-free graph the
two color classes have sizes differing by at most one. -/
theorem shore_bound (free : ClawFree G) {A B : Finset V} (dis : Disjoint A B)
    (aind : G.IsIndepSet A) (bind : G.IsIndepSet B) (conn : ConnectedSet G (A∪B)) :
    A.card≤B.card+1 := by
  let S := A∪B
  let H := G.induce (S:Set V)
  let L := (univ : Finset ↥S).filter (fun v=>v.val∈A)
  let R := (univ : Finset ↥S).filter (fun v=>v.val∈B)
  have cardR : R.card=B.card := by
    let e := Function.Embedding.subtype (fun x=>x∈S)
    have eq : R.map e=B := by
      ext v
      exact ⟨fun h=>by obtain ⟨u,hu,rfl⟩ := mem_map.mp h; exact (mem_filter.mp hu).2,
        fun h=>mem_map.mpr ⟨⟨v,mem_union_right _ h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
    simpa only [card_map] using congrArg Finset.card eq
  have bip : H.IsBipartiteWith L R := by
    refine ⟨Set.disjoint_left.mpr (fun _ hl hr=>disjoint_left.mp dis (mem_filter.mp hl).2 (mem_filter.mp hr).2),?_⟩
    intro v w adj
    have xy : G.Adj v.val w.val := adj
    simp only [L,R,mem_coe,mem_filter,mem_univ,true_and]
    rcases mem_union.mp v.prop with x|x <;> rcases mem_union.mp w.prop with y|y
    · exact (aind x y xy.ne xy).elim
    · exact Or.inl ⟨x,y⟩
    · exact Or.inr ⟨x,y⟩
    · exact (bind x y xy.ne xy).elim
  have deg (v : ↥S) (hv : v∈R) : H.degree v≤2 := by
    let e := Function.Embedding.subtype (fun x=>x∈S)
    let K := (H.neighborFinset v).map e
    have left : K⊆A := by
      rintro x h
      obtain ⟨w,hw,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp (bip.symm.mem_of_mem_adj hv ((H.mem_neighborFinset v w).mp hw))).2
    have bound := free v.val K (aind.mono left) (by
      intro x h
      obtain ⟨w,hw,rfl⟩ := mem_map.mp h
      exact (H.mem_neighborFinset v w).mp hw)
    simpa only [K,card_map,card_neighborFinset_eq_degree] using bound
  have lo := (induced_connected G conn).card_vert_le_card_edgeSet_add_one
  change Nat.card ↥S≤Nat.card H.edgeSet+1 at lo
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_eq_fintype_card,←edgeFinset_card,
    show S.card=A.card+B.card from card_union_of_disjoint dis] at lo
  have hi : H.edgeFinset.card≤2*B.card := calc
    _ = ∑v∈R,H.degree v := (isBipartiteWith_sum_degrees_eq_card_edges' bip).symm
    _ ≤ ∑_v∈R,2 := sum_le_sum deg
    _ = _ := by simp [cardR,mul_comm]
  omega

end Indep
end
end GraphPolyNormal
