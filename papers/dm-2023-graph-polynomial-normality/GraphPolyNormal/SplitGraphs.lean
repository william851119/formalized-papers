import GraphPolyNormal.SplitPeak
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace GraphPolyNormal.Examples
open SimpleGraph Finset Polynomial Match
open scoped Classical
noncomputable section

abbrev Vertices (a b l : ℕ) := Fin a ⊕ (Fin b ⊕ Fin l)

/-- The first two parts span a complete bipartite graph. The first part may
also be made complete. The final part consists of isolated vertices. -/
def splitGraph (a b l : ℕ) (clique : Bool) : SimpleGraph (Vertices a b l) where
  Adj
    | .inl x,.inl y=>clique=true ∧ x≠y
    | .inl _,.inr (.inl _)=>True
    | .inr (.inl _),.inl _=>True
    | _,_=>False
  symm := ⟨by rintro (x|x|x) (y|y|y) <;> simp [ne_comm]⟩
  loopless := ⟨by rintro (x|x|x) <;> simp⟩

private def left (a b l : ℕ) : Finset (Vertices a b l) := univ.map Function.Embedding.inl
private def right (a b l : ℕ) : Finset (Vertices a b l) := univ.map (Function.Embedding.inl.trans Function.Embedding.inr)

private theorem mem_left {a b l : ℕ} {v : Vertices a b l} : v∈left a b l ↔ ∃x,v=.inl x := by
  simp [left,eq_comm]

private theorem mem_right {a b l : ℕ} {v : Vertices a b l} : v∈right a b l ↔ ∃y,v=.inr (.inl y) := by
  simp [right,eq_comm]

private theorem across (a b l : ℕ) (c : Bool) : Across (splitGraph a b l c) (left a b l) (right a b l) := by
  constructor
  · apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨_,rfl⟩ := mem_left.mp hx
    obtain ⟨_,impossible⟩ := mem_right.mp hy
    cases impossible
  · intro x hx y hy _
    obtain ⟨_,rfl⟩ := mem_right.mp hx
    obtain ⟨_,rfl⟩ := mem_right.mp hy
    exact id
  · intro x hx y hy
    obtain ⟨_,rfl⟩ := mem_left.mp hx
    obtain ⟨_,rfl⟩ := mem_right.mp hy
    trivial

private theorem no_isolates (a b l : ℕ) (c : Bool) :
    matchingPolynomial (splitGraph a b l c)=Match.on (splitGraph a b l c) (left a b l∪right a b l) := by
  rw [←on_univ,Match.on,Match.on]
  apply congrArg (indepOn _)
  ext ⟨e,he⟩
  simp only [edgesOn,mem_filter,mem_univ,true_and,subset_univ,true_iff]
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
    change (splitGraph a b l c).Adj x y at he
    rcases x with x|x|x <;> rcases y with y|y|y <;> simp_all [splitGraph,mem_left,mem_right]

theorem split_top_count (a b l : ℕ) (c : Bool) (room : a≤b) :
    (matchingPolynomial (splitGraph a b l c)).coeff a=(b.descFactorial a:ℝ) := by
  rw [no_isolates]
  simpa [left,right] using peak (across a b l c) (by simpa [left,right] using room)

theorem split_partition_bound (a b l : ℕ) (c : Bool) {g : ℝ} (gp : 0<g)
    (room : a≤b) (margin : (a:ℝ)+g≤b+1) :
    (matchingPolynomial (splitGraph a b l c)).eval 1≤b.descFactorial a*(1+1/g+(a:ℝ)/g^2)^a := by
  rw [no_isolates]
  have h := partition_bound (N:=(a:ℝ)) gp (across a b l c) (by simp [left]) (by simpa [left,right] using room)
    (by simpa [left,right] using margin)
  simpa only [left,right,card_map,card_univ,Fintype.card_fin,cost] using h

theorem split_matchingNumber (a b l : ℕ) (c : Bool) (room : a≤b) : matchingNumber (splitGraph a b l c)=a := by
  rw [←matching_degree,no_isolates]
  apply le_antisymm
  · simpa [left] using on_degree_le (across a b l c)
  · apply le_natDegree_of_ne_zero
    rw [←no_isolates,split_top_count _ _ _ _ room]
    exact_mod_cast (Nat.descFactorial_pos.mpr room).ne'

theorem split_vertex_count (a b l : ℕ) : Fintype.card (Vertices a b l)=a+b+l := by
  simp [Vertices,add_assoc]

private theorem degree_left (a b l : ℕ) (c : Bool) (x : Fin a) :
    (splitGraph a b l c).degree (.inl x)=b+(if c then a-1 else 0) := by
  let G := splitGraph a b l c
  let v : Vertices a b l := .inl x
  have mem : v∈left a b l := mem_left.mpr ⟨x,rfl⟩
  have eq : G.neighborFinset v=((if c then (left a b l).erase v else ∅)∪right a b l) := by
    ext y
    cases c <;> rcases y with y|y|y <;> simp [G,v,splitGraph,mem_left,mem_right,ne_comm]
  rw [←card_neighborFinset_eq_degree,eq]
  cases c
  · simp [right]
  · simp only [if_true]
    rw [card_union_of_disjoint ((across a b l true).disjoint.mono_left (erase_subset ..)),card_erase_of_mem mem]
    simp [left,right,add_comm]

theorem split_edges (a b l : ℕ) (c : Bool) :
    2*(splitGraph a b l c).edgeFinset.card=2*a*b+(if c then a*(a-1) else 0) := by
  let G := splitGraph a b l c
  have r (y : Fin b) : G.degree (.inr (.inl y))=a := by
    rw [←card_neighborFinset_eq_degree]
    have eq : G.neighborFinset (.inr (.inl y))=left a b l := by
      ext v; rcases v with x|x|x <;> simp [G,splitGraph,mem_left]
    simp [eq,left]
  have iso (z : Fin l) : G.degree (.inr (.inr z))=0 := by
    rw [←card_neighborFinset_eq_degree,card_eq_zero]
    ext v; rcases v with x|x|x <;> simp [G,splitGraph]
  change 2*G.edgeFinset.card=_
  rw [←G.sum_degrees_eq_twice_card_edges,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [r,iso,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,add_zero]
  cases c <;> simp [G,degree_left] <;> ring

end
end GraphPolyNormal.Examples
