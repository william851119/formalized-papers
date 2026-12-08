import BrownErdosSos.Conflicts

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [Fintype X]

def carriers (A : I→Finset X) (x : X) := univ.filter fun i=>x∈A i
def excess (A : I→Finset X) := ∑x : X,((carriers A x).card-1)

theorem carrier_total (A : I→Finset X) : ∑x,(carriers A x).card=∑i,(A i).card := by
  have iden (i : I) : A i=univ.filter (fun x=>x∈A i) := by ext x; simp
  conv_rhs => arg 2; ext i; rw [iden i]
  simp only [carriers,card_eq_sum_ones,sum_filter]
  exact sum_comm

theorem excess_add_union [DecidableEq X] (A : I→Finset X) :
    excess A+(univ.biUnion A).card=∑i,(A i).card := by
  have U : univ.biUnion A=univ.filter fun x=>(carriers A x).Nonempty := by
    ext x
    simp [carriers,Finset.Nonempty]
  rw [←carrier_total,U,excess,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs with ne
  · have := card_pos.mpr ne; omega
  · have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne); omega

omit [Fintype X] in
theorem carriers_mono {A D : I→Finset X} (sub : ∀i,D i⊆A i) (x : X) :
    carriers D x⊆carriers A x :=
  fun i h=>mem_filter.mpr ⟨mem_univ _, sub i (mem_filter.mp h).2⟩

theorem excess_mono {A D : I→Finset X} (sub : ∀i,D i⊆A i) : excess D≤excess A :=
  sum_le_sum fun x _=>Nat.sub_le_sub_right (card_le_card (carriers_mono sub x)) _

/-- Equality of excesses forces every shared vertex to survive in all its pieces. -/
theorem shared_retained {A D : I→Finset X} (sub : ∀i,D i⊆A i) (eq : excess D=excess A)
    {x : X} {i j : I} (ne : i≠j) (hi : x∈A i) (hj : x∈A j) : x∈D i := by
  by_contra no
  have mono := carriers_mono sub x
  have lt : (carriers D x).card<(carriers A x).card :=
    card_lt_card (ssubset_of_subset_of_ne mono (fun e=>no ((mem_filter.mp
      (show i∈carriers D x from e ▸ mem_filter.mpr ⟨mem_univ _,hi⟩)).2)))
  have two : 1<(carriers A x).card := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,ne⟩
  exact eq.not_lt (sum_lt_sum (fun y _=>Nat.sub_le_sub_right (card_le_card (carriers_mono sub y)) 1)
    ⟨x,mem_univ _,by omega⟩)

variable {V : Type*} [Fintype V] {N q : ℕ}

theorem excess_copyPoints (F : Fin q→Transversal V N) :
    excess (fun i=>copyPoints (F i))=vertexOverlap F := by
  have total := excess_add_union (fun i=>copyPoints (F i))
  have sets : univ.biUnion (fun i=>copyPoints (F i))=imageVertices F := by
    ext ⟨v,z⟩
    simp [copyPoints,imageVertices,embed]
  have total' : excess (fun i=>copyPoints (F i))+(imageVertices F).card =
      ∑i,(copyPoints (F i)).card := by
    calc
      _ = excess (fun i=>copyPoints (F i))+(univ.biUnion fun i=>copyPoints (F i)).card := by rw [sets]
      _ = _ := total
  have count (i : Fin q) : (copyPoints (F i)).card=Fintype.card V := by simp [copyPoints]
  simp only [count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total'
  exact Nat.eq_sub_of_add_eq total'

omit [Fintype V] in
theorem unionParts_vertices (F : Fin q→Transversal V N) (D : Fin q→Graph V) :
    vertices (unionParts F D)=univ.biUnion fun i=>(vertices (D i)).map (embed (F i)) := by
  simp_rw [←Packing.vertices_relabel]
  ext v
  simp only [vertices,unionParts,mem_biUnion,mem_univ,true_and]
  aesop

end
end BrownErdosSos.Alteration
