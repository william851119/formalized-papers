import UniformWitnesses.ManyCenters
import UniformWitnesses.TwoCenters

namespace UniformWitnesses.Construction
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Section 3.2, the Vandermonde summand for exactly t centers. -/
theorem section3_2_layer {K : Finset V} (o : Finset V → V) (z : V) (hz : z∈K)
    (ho : ∀ A, o A∈K) {d t : ℕ} (pos : 0<t) (cap : t≤d+1) :
    ((family K o d).filter fun X => (X∩K).card=t).card =
      (K.card-1).choose (t-1) * (Fintype.card V-K.card).choose (d+1-t) := by
  rw [family_layer_card o z hz ho]
  let C := (K.erase z).powersetCard (t-1)
  let T := ((univ : Finset V)\K).powersetCard (d+1-t)
  let F := (star z d).filter fun X => (X∩K).card=t
  have source (X : Finset V) : X∈F ↔ (X.card=d+1 ∧ z∈X) ∧ (X∩K).card=t := by
    simp only [F,star,SmallVC.Polynomial.fullStar,mem_filter,SmallVC.Polynomial.mem_layer]
  have target (I A : Finset V) : (I,A)∈C×ˢT ↔
      (I⊆K.erase z ∧ I.card=t-1) ∧ (A⊆univ\K ∧ A.card=d+1-t) := by
    simp only [C,T,mem_product,mem_powersetCard]
  let split (X : Finset V) := ((X∩K).erase z,X\K)
  let join (q : Finset V × Finset V) := insert z q.1 ∪ q.2
  have fj (I A : Finset V) (hi : I⊆K.erase z) (ha : A⊆univ\K) :
      ((join (I,A))∩K)=insert z I ∧ join (I,A)\K=A := by
    have cen : insert z I⊆K := insert_subset hz (hi.trans (erase_subset ..))
    have out : Disjoint A K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp (ha h)).2)
    dsimp [join]
    rw [union_inter_distrib_right,inter_eq_left.mpr cen,disjoint_iff_inter_eq_empty.mp out,
      union_empty,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr cen,
      sdiff_eq_self_of_disjoint out,empty_union]
    exact ⟨rfl,rfl⟩
  have eq : F.card=(C×ˢT).card := by
    apply card_bij' (fun X _ => split X) (fun q _ => join q)
    · intro X hx
      obtain ⟨⟨sz,zx⟩,ic⟩ := (source X).mp hx
      apply (target ..).mpr
      exact ⟨⟨erase_subset_erase _ inter_subset_right,by rw [card_erase_of_mem (mem_inter.mpr ⟨zx,hz⟩),ic]⟩,
        ⟨sdiff_subset_sdiff_left _ (subset_univ _),by have := card_sdiff_add_card_inter X K; omega⟩⟩
    · rintro ⟨I,A⟩ hq
      obtain ⟨⟨hi,ic⟩,⟨ha,ac⟩⟩ := (target I A).mp hq
      have zi : z∉I := fun h => (mem_erase.mp (hi h)).1 rfl
      have dis : Disjoint (insert z I) A := disjoint_left.mpr (fun v hc hv =>
        (mem_sdiff.mp (ha hv)).2 ((insert_subset hz (hi.trans (erase_subset ..))) hc))
      apply (source _).mpr
      have h := (fj I A hi ha).1
      refine ⟨⟨?_,mem_union_left _ (mem_insert_self ..)⟩,?_⟩
      · dsimp [join]
        rw [card_union_of_disjoint dis,card_insert_of_notMem zi,ic,ac]
        omega
      · rw [h,card_insert_of_notMem zi,ic]; omega
    · intro X hx
      have zx := ((source X).mp hx).1.2
      simp only [join,split,insert_erase (mem_inter.mpr ⟨zx,hz⟩)]
      ext v
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    · rintro ⟨I,A⟩ hq
      obtain ⟨⟨hi,_⟩,⟨ha,_⟩⟩ := (target I A).mp hq
      have zi : z∉I := fun h => (mem_erase.mp (hi h)).1 rfl
      simp only [split,(fj I A hi ha).1,(fj I A hi ha).2,erase_insert zi]
  change F.card=_
  rw [eq,card_product]
  simp [C,T,card_powersetCard,card_erase_of_mem hz,card_sdiff_of_subset (subset_univ _)]

/-- Summing the layers gives the Vandermonde count in the §3.2 proof. -/
theorem section3_2_count {s d : ℕ} (M : Blocks V s) (width : M.K.card≤d+1) :
    (M.F d).card =
      ∑ t ∈ Icc 1 M.K.card, (M.K.card-1).choose (t-1)*(Fintype.card V-M.K.card).choose (d+1-t) := by
  let f (X : Finset V) := (X∩M.K).card
  have mem {X : Finset V} (hX : X∈M.F d) : f X∈Icc 1 M.K.card :=
    mem_Icc.mpr ⟨card_pos.mpr (centers_hit M.owner_mem hX),card_le_card inter_subset_right⟩
  have total := sum_card_fiberwise_eq_card_filter (M.F d) (Icc 1 M.K.card) f
  rw [filter_true_of_mem fun _ hX => mem hX] at total
  rw [←total]
  apply sum_congr rfl
  intro t ht
  exact section3_2_layer M.owner M.z (mem_insert_self _ _) M.owner_mem (mem_Icc.mp ht).1
    ((mem_Icc.mp ht).2.trans width)

/-- With two centers, the block construction is the first construction with
a distinguished tail of size s (the paper's m=s+2). -/
theorem section3_2_two {s : ℕ} (M : Blocks V s) {i : V} (single : M.P={i}) (d : ℕ) :
    M.F d=twoFamily i M.z (M.S i) d s := by
  have ip : i∈M.P := single ▸ mem_singleton_self _
  have sk : M.K={i,M.z} := by simp [Blocks.K,single,pair_comm]
  have owner (A : Finset V) : M.owner A=twoOwner i M.z (M.S i) s A := by
    by_cases h : M.S i⊆A
    · have cut : s≤(A∩M.S i).card := by simp [inter_eq_right.mpr h,M.size i ip]
      have ex : ∃ v∈M.P, M.S v⊆A := ⟨i,ip,h⟩
      have eq : ex.choose=i := mem_singleton.mp (single ▸ ex.choose_spec.1)
      simp only [Blocks.owner,dif_pos ex,eq,twoOwner,if_pos cut]
    · have cut : ¬s≤(A∩M.S i).card := by
        intro large
        have eq := eq_of_subset_of_card_le (inter_subset_right (s₁:=A) (s₂:=M.S i))
          (by rwa [M.size i ip])
        exact h (inter_eq_right.mp eq)
      have none : ∀ j∈M.P, ¬M.S j⊆A := by simpa [single] using h
      simp [M.owner_default none,twoOwner,cut]
  ext X
  simp [Blocks.mem_F,twoFamily,mem_family,owner,sk]

end
end UniformWitnesses.Construction
