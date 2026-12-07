import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem single_edge_bound {α : Type*} {S G C : Finset α} {U L : ℝ}
    (sc : S ⊆ C) (gc : G ⊆ C) (upper : (C.card:ℝ) ≤ U) (lower : L ≤ G.card)
    (one : (S ∩ G).card ≤ 1) : (S.card : ℝ) ≤ U-L+1 := by
  have rem := Finset.card_le_card (Finset.sdiff_subset_sdiff sc (Subset.rfl : G ⊆ G))
  have eq := card_sdiff_add_card_inter S G
  have eq' := card_sdiff_add_card_inter C G
  rw [inter_eq_right.mpr gc] at eq'
  have arith : S.card + G.card ≤ C.card + 1 := by omega
  have realbd : (S.card : ℝ) + G.card ≤ C.card + 1 := by exact_mod_cast arith
  linarith

/-- The final counting step of Proposition 12. Each coarse first-coordinate bin
contains at most U points and at least L points in its prescribed smaller box.
If the selected set is large, one smaller box meets the open interval between
its extreme first coordinates. -/
theorem sandwich_bins {α : Type*} (Z : Finset α) (key group : α → ℕ)
    (C G : ℕ → Finset α) {U L : ℝ} (pos : 0<L) (capacity : 2*L ≤ U)
    (large : 2*(U-L+1) < (Z.card:ℝ))
    (monotone : ∀ {x y}, key x ≤ key y → group x ≤ group y)
    (injective : Set.InjOn key (Z : Set α))
    (cover : ∀ z∈Z, z∈C (group z))
    (inner : ∀ j, G j ⊆ C j) (address : ∀ j, ∀ y∈G j, group y=j)
    (counts : ∀ z∈Z, (C (group z)).card ≤ U ∧ L ≤ (G (group z)).card) :
    ∃ j, ∃ y ∈ G j, ∃ x ∈ Z, ∃ z ∈ Z, key x < key y ∧ key y < key z := by
  classical
  have hp : (0:ℝ) < Z.card := by linarith
  have nonempty := Finset.card_pos.mp (show 0 < Z.card by exact_mod_cast hp)
  obtain ⟨a,ha,lo⟩ := exists_min_image Z key nonempty
  letI : Nonempty α := ⟨a⟩
  obtain ⟨b,hb,hi⟩ := exists_max_image Z key nonempty
  have groups : group a ≤ group b := monotone (lo b hb)
  have strict {x y : α} (ord : group x < group y) : key x < key y :=
    lt_of_not_ge (fun bad => (not_le_of_gt ord) (monotone bad))
  by_contra! no
  let fiber (j : ℕ) := Z.filter (fun z => group z=j)
  have subset (j : ℕ) : fiber j ⊆ C j := by
    intro z hz
    obtain ⟨hz,addr⟩ := mem_filter.mp hz
    simpa only [←addr] using cover z hz
  have ends (z : α) (hz : z∈Z) : group z=group a ∨ group z=group b := by
    by_contra! avoid
    have left : group a < group z := lt_of_le_of_ne (monotone (lo z hz)) avoid.1.symm
    have right : group z < group b := lt_of_le_of_ne (monotone (hi z hz)) avoid.2
    have occ := pos.trans_le (counts z hz).2
    obtain ⟨y,hy⟩ := card_pos.mp (show 0<(G (group z)).card by exact_mod_cast occ)
    rw [←address _ y hy] at left right
    exact not_le_of_gt (strict right) (no _ y hy a ha b hb (strict left))
  by_cases same : group a = group b
  · have all : Z ⊆ fiber (group a) := by
      intro z hz
      exact mem_filter.mpr ⟨hz,(ends z hz).elim id (fun i => i.trans same.symm)⟩
    have bound : (Z.card:ℝ) ≤ (C (group a)).card := by exact_mod_cast card_le_card (all.trans (subset _))
    linarith [(counts a ha).1]
  have lt := lt_of_le_of_ne groups same
  have edge (c : α) (hc : c∈Z) (side : c=a ∨ c=b) :
      ((fiber (group c)).card:ℝ) ≤ U-L+1 := by
    apply single_edge_bound (subset _) (inner _) (counts c hc).1 (counts c hc).2
    apply (card_le_one_iff_subset_singleton).mpr
    refine ⟨c,?_⟩
    intro z hz
    obtain ⟨zf,zg⟩ := mem_inter.mp hz
    obtain ⟨zmem,addr⟩ := mem_filter.mp zf
    apply mem_singleton.mpr
    apply injective zmem hc
    rcases side with eq | eq
    · subst c
      apply le_antisymm _ (lo z zmem)
      by_contra! after
      exact not_le_of_gt (strict (addr.trans_lt lt)) (no _ z zg a ha b hb after)
    · subst c
      apply le_antisymm (hi z zmem) _
      by_contra! before
      exact not_le_of_gt before (no _ z zg a ha b hb (strict (lt.trans_eq addr.symm)))
  have S : Z ⊆ fiber (group a) ∪ fiber (group b) := by
    intro z hz
    rcases ends z hz with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have both := (card_le_card S).trans (card_union_le ..)
  have bothR : (Z.card:ℝ) ≤ (fiber (group a)).card+(fiber (group b)).card := by exact_mod_cast both
  linarith [edge a ha (Or.inl rfl), edge b hb (Or.inr rfl)]

end
end ConvexHoles
