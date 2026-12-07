import SmallVC.Partition
import SmallVC.LinkCounts
import Mathlib.Tactic.Linarith

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

/-- Restrict the complementary links to members whose d-element witness
avoids J. Their images are distinct edges. The discarded terms account for
the |J|² n^(d−1) error in equation (3). -/
theorem sum_linkY_on {n d M : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {F : Finset (Finset (Fin n))} {B : Finset (Fin n) → Finset (Fin n)}
    (uniform : Uniform F (d+1)) (missing : ∀ A ∈ F, Missing F A (B A))
    (fib : ∀ W, (F.filter (fun A => B A=W)).card ≤ M)
    (J : Finset (Fin n)) (non : J.Nonempty) :
    ∑ v ∈ J, (linkY F B v).card ≤ (outsideEdges F J).card +
      (d*M+1)*J.card^2*n^(d-1) := by
  let G := F.filter fun A => (B A).card=d ∧ Disjoint (B A) J ∧ (A∩J).Nonempty
  let L := F.filter fun A => (B A).card ≤ d-1
  let H := F.filter fun A => (B A).card=d ∧ ¬Disjoint (B A) J
  have LC := global_short_count hn fib (d-1)
  change L.card ≤ _ at LC
  rw [Nat.sub_add_cancel hd] at LC
  have privateInj (T : Finset (Finset (Fin n))) (ht : T ⊆ F)
      (sz : ∀ A∈T, (B A).card = d) : Set.InjOn B T := by
    intro A ha X hx e
    exact (missing A (ht ha)).unique_superset uniform (ht ha) (ht hx) (sz A ha)
      (e.symm ▸ (missing X (ht hx)).1)
  have hInj := privateInj H (filter_subset _ _) (fun A ha => (mem_filter.mp ha).2.1)
  let T := J ×ˢ (univ : Finset (Fin n)).powersetCard (d-1)
  have hc : H.card ≤ J.card * n^(d-1) := by
    have contain : H.image B ⊆ T.image (fun p => insert p.1 p.2) := by
      intro W hw
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hw
      obtain ⟨_,sz,hit⟩ := mem_filter.mp ha
      obtain ⟨x,xb,xj⟩ := not_disjoint_iff.mp hit
      exact mem_image.mpr ⟨(x,(B A).erase x),mem_product.mpr ⟨xj,mem_powersetCard_univ.mpr
        (by rw [card_erase_of_mem xb,sz])⟩,insert_erase xb⟩
    calc
      H.card = (H.image B).card := (card_image_of_injOn hInj).symm
      _ ≤ _ := card_le_card contain
      _ ≤ T.card := card_image_le
      _ ≤ _ := by
        dsimp only [T]
        rw [card_product,card_powersetCard,card_univ,Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_pow ..)
  have standard (A : Finset (Fin n)) (ha : A∈G) : (A \ B A).card=1 := by
    obtain ⟨af,sz,_,_⟩ := mem_filter.mp ha
    rw [card_sdiff_of_subset (missing A af).1,uniform A af,sz]
    omega
  have gc : G.card ≤ (outsideEdges F J).card := by
    apply card_le_card_of_injOn B _ (privateInj G (filter_subset _ _) (fun A h => (mem_filter.mp h).2.1))
    intro A ha
    obtain ⟨af,sz,dis,hit⟩ := mem_filter.mp ha
    obtain ⟨x,xe⟩ := card_eq_one.mp (standard A ha)
    have sub := (missing A af).1
    obtain ⟨z,hz⟩ := hit
    obtain ⟨za,zj⟩ := mem_inter.mp hz
    have zb : z∉B A := fun h => disjoint_left.mp dis h zj
    have eq : z=x := mem_singleton.mp (xe ▸ mem_sdiff.mpr ⟨za,zb⟩)
    subst z
    have ij : A ∩ J = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨za,zj⟩))
      intro y hy
      obtain ⟨ya,yj⟩ := mem_inter.mp hy
      exact xe ▸ mem_sdiff.mpr ⟨ya,fun h => disjoint_left.mp dis h yj⟩
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨af,by rw [ij,card_singleton]⟩,?_⟩
    apply Subset.antisymm
    · intro y hy
      obtain ⟨ya,yj⟩ := mem_sdiff.mp hy
      by_contra no
      have eq : y=x := mem_singleton.mp (xe ▸ mem_sdiff.mpr ⟨ya,no⟩)
      exact yj (eq ▸ zj)
    · intro y hy
      exact mem_sdiff.mpr ⟨sub hy,disjoint_left.mp dis hy⟩
  have one (v) (hv : v∈J) : (linkY F B v).card ≤
      (G.filter (fun A => v ∈ A \ B A)).card + (L.card+H.card) := by
    rw [card_linkY]
    have cover : F.filter (fun A => v ∈ A \ B A) ⊆ (G.filter (fun A => v∈ A \ B A)) ∪ (L∪H) := by
      intro A ha
      obtain ⟨af,vm⟩ := mem_filter.mp ha
      by_cases high : (B A).card=d
      · by_cases dis : Disjoint (B A) J
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
            ⟨af,high,dis,⟨v,mem_inter.mpr ⟨(mem_sdiff.mp vm).1,hv⟩⟩⟩,vm⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨af,high,dis⟩))
      · have lt := (missing A af).card_lt af
        rw [uniform A af] at lt
        exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨af,by omega⟩))
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le L H) _))
  have weight : ∑ v∈J, (G.filter (fun A => v∈ A \ B A)).card ≤ G.card := by
    calc
      _ = ∑ v∈J, ∑ A∈G, if v ∈ A \ B A then 1 else 0 := by simp
      _ = ∑ A∈G, ∑ v∈J, if v ∈ A \ B A then 1 else 0 := sum_comm
      _ ≤ ∑ _ ∈ G, 1 := by
        apply sum_le_sum
        intro A ha
        rw [sum_boole]
        apply (card_le_card (show J.filter (· ∈ A \ B A) ⊆ A \ B A from fun _ h => (mem_filter.mp h).2)).trans
        exact (standard A ha).le
      _ = _ := by simp
  have jpos : 1≤J.card := card_pos.mpr non
  calc
    _ ≤ _ := sum_le_sum one
    _ = (∑ v∈J, (G.filter (fun A => v∈ A \ B A)).card) + J.card*(L.card+H.card) := by
      simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (weight.trans gc) (Nat.mul_le_mul_left J.card (Nat.add_le_add LC hc))
    _ ≤ _ := by
      apply Nat.add_le_add_left
      have jsq := Nat.mul_le_mul_left J.card jpos
      simp only [Nat.mul_one] at jsq
      nlinarith only [Nat.mul_le_mul_right (d*M*n^(d-1)) jsq]

end
end SmallVC
