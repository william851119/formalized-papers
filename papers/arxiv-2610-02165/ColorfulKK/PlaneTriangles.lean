import ColorfulKK.AffineDirections
import ColorfulKK.CliqueBlowup

namespace ColorfulKK.Graph
open Finset CliquePowers
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

omit [Fintype V] [DecidableEq V] in
theorem rainbow_tuple (x : Fin 3→V) : Clique.properTuple G x ↔ G.Rainbow (x 0) (x 1) (x 2) := by
  constructor
  · intro h
    have inj := Clique.properTuple_injective G h
    refine ⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),h.1 0 1 (by decide),h.1 0 2 (by decide),
      h.1 1 2 (by decide),h.2 0 1 2 (by decide) (by decide) (by decide),?_,?_⟩
    · rw [G.symm (x 0) (x 1)]
      exact h.2 1 0 2 (by decide) (by decide) (by decide)
    · rw [G.symm (x 0) (x 2),G.symm (x 1) (x 2)]
      exact h.2 2 0 1 (by decide) (by decide) (by decide)
  · rintro ⟨_,_,_,p,q,r',d,e,f⟩
    have c10 := G.symm (x 1) (x 0)
    have c20 := G.symm (x 2) (x 0)
    have c21 := G.symm (x 2) (x 1)
    constructor
    · intro i j ij
      fin_cases i <;> fin_cases j <;> first | contradiction | assumption | solve | grind
    · intro i j k ij ik jk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | assumption | solve | grind

def rainbowEquiv : G.Sample 3 ≃ {v : V×V×V // G.Rainbow v.1 v.2.1 v.2.2} :=
  (Clique.tupleEquiv G).trans {
    toFun x := ⟨(x.val 0,x.val 1,x.val 2),(G.rainbow_tuple x.val).mp x.prop⟩
    invFun z := ⟨![z.val.1,z.val.2.1,z.val.2.2],(G.rainbow_tuple _).mpr z.prop⟩
    left_inv x := Subtype.ext (by funext i; fin_cases i <;> rfl)
    right_inv _ := rfl }

def extensionEquiv : {v : V×V×V // G.Rainbow v.1 v.2.1 v.2.2} ≃
    (Σx : V,Σy : ↥(univ.erase x),↥(G.extensions x y.val)) where
  toFun z := ⟨z.val.1,⟨z.val.2.1,mem_erase.mpr ⟨z.prop.1.symm,mem_univ _⟩⟩,⟨z.val.2.2,mem_filter.mpr ⟨mem_univ _,z.prop⟩⟩⟩
  invFun s := ⟨(s.1,s.2.1.val,s.2.2.val),(mem_filter.mp s.2.2.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem triangles_from_extensions (e : ℕ) (count : ∀ x y,x≠y→(G.extensions x y).card=e) :
    6*(G.cliques 3).card=Fintype.card V*(Fintype.card V-1)*e := by
  have eq := Fintype.card_congr (G.rainbowEquiv.trans G.extensionEquiv)
  change Fintype.card (G.Sample 3)=_ at eq
  rw [Ordered.card (G.cliques_uniform 3)] at eq
  simp only [Fintype.card_sigma,Fintype.card_coe] at eq
  have sumY (x : V) : (∑y : ↥(univ.erase x), (G.extensions x y).card)=(Fintype.card V-1)*e := by
    simp only [count _ _ (mem_erase.mp (Subtype.property _)).1.symm,sum_const,card_univ,
      Fintype.card_coe,card_erase_of_mem (mem_univ _),nsmul_eq_mul,Nat.cast_id]
  simpa only [sumY,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc,show Nat.factorial 3=6 by decide] using eq

theorem complete_edges (comp : G.Complete) : 2*(G.cliques 2).card=Fintype.card V*(Fintype.card V-1) := by
  have eq : G.cliques 2=univ.powersetCard 2 := by
    ext S
    rw [G.mem_cliques,mem_powersetCard]
    simp only [subset_univ,true_and]
    refine ⟨And.left,fun sz=>⟨sz,fun _ _ _ _ ne=>comp ne,?_⟩⟩
    intro x hx y hy z hz xy xz yz
    have sub : {x,y,z}⊆S := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have bound := card_le_card sub
    rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz,sz] at bound
    omega
  rw [eq,card_powersetCard,card_univ]
  generalize Fintype.card V=n
  cases n with
  | zero => decide
  | succ n => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm

theorem PlaneColoring.edge_triangle_counts {G : Graph V r} (h : G.PlaneColoring) :
    2*(G.cliques 2).card=(r-1)^2*((r-1)^2-1) ∧
    6*(G.cliques 3).card=(r-1)^2*((r-1)^2-1)*((r-1)*(r-2)) := by
  simpa only [←h.points] using And.intro (G.complete_edges h.complete)
    (G.triangles_from_extensions _ h.lineModel.planeCounts.rainbow)

end
end ColorfulKK.Graph
