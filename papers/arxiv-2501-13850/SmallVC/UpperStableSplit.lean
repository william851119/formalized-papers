import SmallVC.UpperStability
import SmallVC.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SmallVC
open Finset
noncomputable section

/-- If every member contains the same vertex, the family embeds in its
full star, whether or not every star member is present. -/
theorem common_vertex_bound {n d : ℕ} {F : Finset (Finset (Fin n))}
    (uniform : Uniform F (d+1)) {z : Fin n} (center : ∀ X∈F, z∈X) :
    F.card ≤ (n-1).choose d := by
  have sub : F ⊆ ((univ : Finset (Fin n)).powersetCard (d+1)).filter ({z}⊆·) := by
    intro A ha
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,uniform A ha⟩,
      singleton_subset_iff.mpr (center A ha)⟩
  have bound := card_le_card sub
  simpa only [card_filter_powersetCard_subset _ _ _ (subset_univ {z})
    (by simp : ({z}:Finset (Fin n)).card≤d+1),card_singleton,card_univ,Fintype.card_fin,
    Nat.add_one_sub_one] using bound

/-- In the acyclic case, the three alternatives in Claim 5.6 give the
two deficits required by the stability estimate. -/
theorem good_case_bounds {n d t : ℕ} (hd : 2≤d) {F : Finset (Finset (Fin n))}
    {G : Finset (Fin n)} {b : Fin n → Fin n} (bad : ∀ a∈G, b a∉G)
    (closed : ∀ X∈F, ∀ a∈X, a∈G → b a∈X) (nonstar : ∀ z, ∃ X∈F, z∉X)
    (remain : F.card ≤ t+6*(n-G.card)*n^(d-2))
    (anywhere : t+(n-1-G.card).choose d ≤ (n-1).choose d)
    (many : (∃ a∈G, ∃ a'∈G, b a≠b a') → t+(G.card-1).choose (d-1) ≤ (n-1).choose d)
    (single : ∀ z, z∉G → (∀ a∈G, b a=z) → (∃ X∈F, Disjoint X G ∧ z∉X) →
      t+G.card.choose (d-1) ≤ (n-1).choose d) :
    F.card+(n-1-G.card).choose d ≤ (n-1).choose d + 6*(n-G.card)*n^(d-2) ∧
    F.card+(G.card-1).choose (d-1) ≤ (n-1).choose d + 6*(n-G.card)*n^(d-2) := by
  constructor
  · omega
  by_cases non : G.Nonempty
  · by_cases distinct : ∃ a∈G, ∃ a'∈G, b a≠b a'
    · have := many distinct
      omega
    obtain ⟨z,hz⟩ := non
    have same (a) (h : a∈G) : b a=b z := by
      by_contra no
      exact distinct ⟨a,h,z,hz,no⟩
    obtain ⟨X,xf,nx⟩ := nonstar (b z)
    have away : Disjoint X G := disjoint_left.mpr (fun a ax ag => nx (same a ag ▸ closed X xf a ax ag))
    have := single (b z) (bad z hz) same ⟨X,xf,away,nx⟩
    have lim := Nat.choose_le_choose (d-1) (Nat.sub_le G.card 1)
    omega
  · have zero : G.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
    have vanish : (G.card-1).choose (d-1)=0 := Nat.choose_eq_zero_of_lt (by omega)
    omega

end
end SmallVC
