import SmallVC.LowDegree
import SmallVC.Sunflower

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

theorem outsideEdges_uniform {F : Finset (Finset α)} {d : ℕ} (uniform : Uniform F (d+1))
    (J : Finset α) : Uniform (outsideEdges F J) d := by
  intro E h
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  obtain ⟨x,one⟩ := mem_filter.mp hX
  have := card_sdiff_add_card_inter X J
  have := uniform X x
  omega

private theorem firstPart_edge {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J A E : Finset α} {d : ℕ} (hd : 0 < d) (uniform : Uniform F (d+1))
    (missing : ∀ X ∈ F, Missing F X (w X)) (hA : A ∈ partOne F w J d)
    (edge : E ∈ outsideEdges F J) (contains : w A ⊆ E) : E ⊆ A := by
  obtain ⟨af,away,_,size⟩ := mem_filter.mp hA
  have eSize := outsideEdges_uniform uniform J E edge
  obtain ⟨X,hX,rfl⟩ := mem_image.mp edge
  have sub : w A ⊆ A ∩ X := subset_inter (missing A af).1 (contains.trans sdiff_subset)
  have more := card_lt_card (ssubset_of_subset_of_ne sub ((missing A af).2 X (mem_filter.mp hX).1).symm)
  have fit : A ∩ X ⊆ X \ J := by
    intro x h
    obtain ⟨xa,xx⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨xx,fun xj => Finset.disjoint_left.mp away xa xj⟩
  exact (eq_of_subset_of_card_le fit (by omega)) ▸ inter_subset_left

/-- Claim 3.7. Each first-part witness has low degree outside J, and
the sunflower bound limits the number of members with that witness. -/
theorem claim3_7 {n d : ℕ} {F : Finset (Finset (Fin n))} (w : Finset (Fin n) → Finset (Fin n))
    (J : Finset (Fin n)) {K : ℝ} (hd : 0 < d) (large : 404*d ≤ n)
    (small : 4*J.card ≤ n) (uniform : Uniform F (d+1))
    (largest : ∀ A ∈ F, LargestMissing F A (w A))
    (density : ((((univ \ J).powersetCard d) \ outsideEdges F J).card : ℝ) ≤ K*n) :
    ((partOne F w J d).card : ℝ) ≤ (4*d*K) * (((d+3)*(d+1)+1)^(d+1) : ℕ) := by
  classical
  let V := univ \ J
  let E := outsideEdges F J
  let S := lowDegree V E (d-1) (100*d+J.card)
  have maps : partOne F w J d ⊆ F.filter (fun A => w A ∈ S) := by
    intro A hA
    obtain ⟨af,_,away,size⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨af,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,size⟩,?_⟩⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,fun j => Finset.disjoint_left.mp away hx j⟩
    · have sub : E.filter (w A ⊆ ·) ⊆ A.powersetCard d := by
        intro D hD
        obtain ⟨member,contains⟩ := mem_filter.mp hD
        exact mem_powersetCard.mpr ⟨firstPart_edge hd uniform (fun X hx => (largest X hx).1)
          hA member contains,outsideEdges_uniform uniform J D member⟩
      have bound := card_le_card sub
      rw [card_powersetCard,uniform A af,Nat.choose_symm_add,Nat.choose_one_right] at bound
      omega
  have count := (card_le_card maps).trans (witness_count (T:=S) (claim3_2 uniform largest))
  have vSize : V.card = n-J.card := by simp [V,card_sdiff_of_subset]
  have bound := fact3_6 hd large small vSize density
  calc
    ((partOne F w J d).card : ℝ) ≤ (S.card:ℝ) * (((d+3)*(d+1)+1)^(d+1) : ℕ) := by exact_mod_cast count
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)

end SmallVC
