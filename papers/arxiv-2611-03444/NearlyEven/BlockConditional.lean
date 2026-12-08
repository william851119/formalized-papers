import NearlyEven.BlockAssembly

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

theorem depends_other_block (T : Fin b→Finset I) (E : Fin b→(I→Bit)→Prop)
    (disj : Pairwise fun i j=>Disjoint (T i) (T j))
    (dep : ∀i,Depends (T i∪(univ\univ.biUnion T)) (E i)) :
    ∀i j,i≠j→Depends (univ\T i) (E j) := by
  intro i j ne x y agree
  apply dep j x y
  intro e he
  apply agree e
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hi
  rcases mem_union.mp he with hj|outside
  · exact disjoint_left.mp (disj ne) hi hj
  · exact (mem_sdiff.mp outside).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

/-- With the common observation Z fixed, the private coordinates belonging
to distinct children are independent; the equality holds for every Z. -/
theorem fixed_product (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    (T : Fin b→Finset I) (E : Fin b→(I→Bit)→Prop)
    (disj : Pairwise fun i j=>Disjoint (T i) (T j))
    (dep : ∀i,Depends (T i∪(univ\univ.biUnion T)) (E i))
    (z : {i:I // i∉univ.biUnion T}→Bit) :
    let U := univ.biUnion T
    let P := sliceLaw θ lo hi U
    prob P (fun u=>∀i,E i (merge U u z))=∏i,prob P (fun u=>E i (merge U u z)) := by
  intro U P
  let coords (i : Fin b) := (univ : Finset ↥U).filter (fun x=>x.val∈T i)
  let event (i : Fin b) (u : ↥U→Bit) := E i (merge U u z)
  have sub (i : Fin b) : T i⊆U := subset_biUnion_of_mem T (mem_univ i)
  have local' (i : Fin b) : Depends (coords i) (event i) := by
    intro x y agree
    apply dep i
    intro c hc
    rcases mem_union.mp hc with cim|fixed
    · have inU := sub i cim
      simp only [merge,inU,dif_pos]
      exact agree ⟨c,inU⟩ (mem_filter.mpr ⟨mem_univ _,cim⟩)
    · have out : c∉U := (mem_sdiff.mp fixed).2
      simp [merge,out]
  have disj' : Pairwise fun i j=>Disjoint (coords i) (coords j) := by
    intro i j ne
    apply disjoint_left.mpr
    intro c ci cj
    exact disjoint_left.mp (disj ne) (mem_filter.mp ci).2 (mem_filter.mp cj).2
  simpa only [mem_univ,forall_const,P,sliceLaw,event] using independent_product (fun c:↥U=>θ c)
    (fun c=>lo c) (fun c=>hi c) univ coords event local' disj'

end
end NearlyEven
