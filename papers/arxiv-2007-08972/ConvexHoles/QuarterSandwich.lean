import ConvexHoles.Sandwich

namespace ConvexHoles
open Finset
open scoped Classical

private theorem edge_card {α : Type*} {S G C : Finset α} (sc : S ⊆ C) (gc : G ⊆ C)
    (one : (S ∩ G).card ≤ 1) : S.card + G.card ≤ C.card + 1 := by
  classical
  have rem := card_le_card (sdiff_subset_sdiff sc (Subset.rfl : G ⊆ G))
  have hs := card_sdiff_add_card_inter S G
  have hc := card_sdiff_add_card_inter C G
  rw [inter_eq_right.mpr gc] at hc
  omega

/-- The endpoint of the bin argument when a full bin has 32 points. If its
first quarter contains at least two points and at most one inner point, then
62 selected points already enclose an inner point strictly between two keys. -/
theorem sandwich_bins_quarter {α : Type*} (Z : Finset α) (key group : α → ℕ)
    (C G : ℕ → Finset α) (large : 62 ≤ Z.card)
    (monotone : ∀ {x y}, key x ≤ key y → group x ≤ group y)
    (injective : Set.InjOn key (Z : Set α))
    (cover : ∀ z∈Z, z∈C (group z))
    (inner : ∀ j, G j ⊆ C j) (address : ∀ j, ∀ y∈G j, group y=j)
    (counts : ∀ z∈Z, (C (group z)).card ≤ 32 ∧ 2 ≤ (G (group z)).card)
    (quarter : ∀ z∈Z, (C (group z)).card = 32 →
      ∃ Q, Q ⊆ C (group z) ∧ 2 ≤ Q.card ∧ ((G (group z)) ∩ Q).card ≤ 1 ∧
        ∀ x∈Q, ∀ y∈C (group z), y∉Q → key x < key y) :
    ∃ j, ∃ y ∈ G j, ∃ x ∈ Z, ∃ z ∈ Z, key x < key y ∧ key y < key z := by
  classical
  have nonempty := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨a, ha, lo⟩ := exists_min_image Z key nonempty
  letI : Nonempty α := ⟨a⟩
  obtain ⟨b, hb, hi⟩ := exists_max_image Z key nonempty
  let fiber (j : ℕ) := Z.filter (fun z => group z = j)
  have sub (j : ℕ) : fiber j ⊆ C j := by
    intro z hz
    obtain ⟨hz, eq⟩ := mem_filter.mp hz
    simpa only [← eq] using cover z hz
  have strict {x y : α} (ord : group x < group y) : key x < key y :=
    lt_of_not_ge (fun rev => (not_le_of_gt ord) (monotone rev))
  by_contra! no
  have ends (z : α) (hz : z∈Z) : group z = group a ∨ group z = group b := by
    by_contra! avoid
    have left := lt_of_le_of_ne (monotone (lo z hz)) avoid.1.symm
    have right := lt_of_le_of_ne (monotone (hi z hz)) avoid.2
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (counts z hz).2)
    rw [← address _ y hy] at left right
    exact (not_le_of_gt (strict right)) (no _ y hy a ha b hb (strict left))
  have covered : Z ⊆ fiber (group a) ∪ fiber (group b) := by
    intro z hz
    rcases ends z hz with eq | eq
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, eq⟩)
  have distinct : group a ≠ group b := by
    intro eq
    rw [← eq, union_self] at covered
    have cap := (card_le_card (covered.trans (sub _))).trans (counts a ha).1
    omega
  have ordered := lt_of_le_of_ne (monotone (lo b hb)) distinct
  have small_edge (c : α) (hc : c∈Z) (side : c = a ∨ c = b) :
      (fiber (group c)).card + (G (group c)).card ≤ (C (group c)).card + 1 := by
    apply edge_card (sub _) (inner _)
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨c, ?_⟩
    intro w hw
    obtain ⟨wf, wg⟩ := mem_inter.mp hw
    obtain ⟨wz, addr⟩ := mem_filter.mp wf
    apply mem_singleton.mpr
    apply injective wz hc
    rcases side with eq | eq
    · subst c
      apply le_antisymm _ (lo w wz)
      by_contra! after
      exact not_le_of_gt (strict (addr.trans_lt ordered)) (no _ w wg a ha b hb after)
    · subst c
      apply le_antisymm (hi w wz) _
      by_contra! before
      exact not_le_of_gt before (no _ w wg a ha b hb (strict (ordered.trans_eq addr.symm)))
  have total := (card_le_card covered).trans (card_union_le ..)
  have lower_edge := small_edge a ha (Or.inl rfl)
  have upper_edge := small_edge b hb (Or.inr rfl)
  obtain ⟨capA, innerA⟩ := counts a ha
  obtain ⟨capB, innerB⟩ := counts b hb
  have full : (C (group a)).card = 32 := by omega
  have almost : 31 ≤ (fiber (group a)).card := by omega
  obtain ⟨Q, qsub, qcard, qinner, first⟩ := quarter a ha full
  obtain ⟨x, xf, xq⟩ : ∃ x∈fiber (group a), x∈Q := by
    by_contra! miss
    have disjointPart : Q ⊆ C (group a) \ fiber (group a) := by
      intro x hx
      exact mem_sdiff.mpr ⟨qsub hx, fun xf => miss x xf hx⟩
    have bound := card_le_card disjointPart
    rw [card_sdiff_of_subset (sub _)] at bound
    omega
  obtain ⟨y, yg, yq⟩ : ∃ y∈G (group a), y∉Q := by
    by_contra! contained
    rw [inter_eq_left.mpr contained] at qinner
    omega
  have last : key y < key b := strict ((address _ y yg).trans_lt ordered)
  exact (not_le_of_gt last)
    (no _ y yg x (mem_filter.mp xf).1 b hb (first x xq y (inner _ yg) yq))

end ConvexHoles
