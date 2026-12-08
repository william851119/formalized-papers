import KKEntropy.Higher
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KKEntropy.Higher
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- One color class of the omitted pairs is a perfect matching. -/
def PerfectPairs (C : Coloring V d) : Prop := ∀ c x,
  ∃! y, y≠x ∧ C (univ\({x,y}:Finset V))=some c

private theorem co_two (n : ℕ) (s : n=d+1) (p : 0<d) (E : Finset V)
    (card : Fintype.card V=n) (sz : E.card=d-1) : (univ\E).card=2 := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card,sz]
  omega

private theorem unique_omitted (C : Coloring V d) (matching : PerfectPairs C)
    (hd : 0<d) (vc : Fintype.card V=d+1) (c : Fin d) (x : V) :
    ((edges C c).filter fun E => x∉E).card=1 := by
  obtain ⟨y,⟨yx,col⟩,only⟩ := matching c x
  let W : Finset V := {x,y}
  have wc : W.card=2 := by simp [W,yx.symm]
  have shape : ((edges C c).filter fun E => x∉E)={univ\W} := by
    ext E
    constructor
    · intro h
      obtain ⟨ev,xe⟩ := mem_filter.mp h
      obtain ⟨sz,cc⟩ := (mem_edges ..).mp ev
      have cs := co_two _ rfl hd E vc sz
      have xc : x∈univ\E := mem_sdiff.mpr ⟨mem_univ _,xe⟩
      obtain ⟨t,ht⟩ := card_pos.mp (show 0<((univ\E).erase x).card by rw [card_erase_of_mem xc,cs]; decide)
      have ⟨tx,tc⟩ := mem_erase.mp ht
      have eq : ({x,t}:Finset V)=univ\E := eq_of_subset_of_card_le
        (insert_subset xc (singleton_subset_iff.mpr tc)) (by simp [cs,tx.symm])
      have complement : univ\({x,t}:Finset V)=E := by rw [eq]; simp
      have ty := only t ⟨tx,complement ▸ cc⟩
      exact mem_singleton.mpr (by simpa only [W,ty] using complement.symm)
    · intro he
      obtain rfl := mem_singleton.mp he
      apply mem_filter.mpr
      refine ⟨(mem_edges ..).mpr ⟨?_,col⟩,by simp [W]⟩
      rw [card_sdiff_of_subset (subset_univ _),wc,card_univ,vc]
      omega
  simp [shape]

/-- The complement coloring arising from any one-factorization of K_(d+1)
has (d+1)/2 edges per color, and every d-set is a rainbow clique. -/
theorem matching_counts (C : Coloring V d) (matching : PerfectPairs C)
    (hd : 0<d) (vc : Fintype.card V=d+1) :
    (∀ c, 2*(edges C c).card=d+1) ∧ (cliques C).card=d+1 := by
  constructor
  · intro c
    have total : (∑ x : V,((edges C c).filter fun E => x∉E).card)=d+1 := by
      simp [unique_omitted C matching hd vc,vc]
    simp_rw [card_filter] at total
    rw [sum_comm] at total
    have per (E : Finset V) (hE : E∈edges C c) : (∑ x : V,if x∉E then 1 else 0 : ℕ)=2 := by
      have eq : univ.filter (fun x => x∉E)=univ\E := by ext; simp
      simpa only [←card_filter,eq] using co_two _ rfl hd E vc ((mem_edges ..).mp hE).1
    rw [sum_congr rfl per] at total
    simpa [Nat.mul_comm] using total
  · have full : cliques C=(univ : Finset V).powersetCard d := by
      ext S
      rw [mem_cliques,mem_powersetCard_univ]
      refine ⟨And.left,fun sz => ⟨sz,?_⟩⟩
      intro c
      obtain ⟨x,hx⟩ := card_eq_one.mp (show (univ\S).card=1 by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,vc,sz]; omega)
      obtain ⟨y,⟨yx,col⟩,_⟩ := matching c x
      have comp : univ.erase x=S := by
        have back : univ\(univ\S)=S := by simp
        simpa only [hx,sdiff_singleton_eq_erase] using back
      have mem : y∈S := comp ▸ mem_erase.mpr ⟨yx,mem_univ _⟩
      have eq : S.erase y=univ\({x,y}:Finset V) := by
        rw [←comp]
        ext a
        simp only [mem_erase,mem_univ,and_true,mem_sdiff,mem_insert,mem_singleton,true_and]
        tauto
      exact ⟨y,mem,(congrArg C eq).trans col⟩
    rw [full,card_powersetCard,card_univ,vc]
    exact Nat.choose_succ_self_right d

end
end KKEntropy.Higher
