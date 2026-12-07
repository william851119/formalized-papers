import SmallVC.UpperCycleEstimates
import SmallVC.LinkVC

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

/-- The long-cycle case of Claim 5.5. Use three cycle vertices, apply
Frankl–Pach to the family avoiding them, and directly count completions of
the triple in the remaining family. -/
theorem three_vertices_stability (d : ℕ) (hd : 2≤d) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ {n : ℕ}, N≤n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) →
      (∀ A∈F, ∃ W, Missing F A W) →
      ∀ S : Finset (Fin n), S.card=3 → (∀ A∈F, Disjoint A S ∨ S⊆A) →
      (F.card:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-1) := by
  let B := (2:ℝ)^(d-1)*(d-1).factorial
  have Bpos : 0<B := by dsimp [B]; positivity
  refine ⟨1/B,one_div_pos.mpr Bpos,2*(d+3),?_⟩
  intro n hn F uni missing S sz dich
  let V := univ\S
  let G := F.filter (Disjoint · S)
  let H := F.filter (fun X => ¬Disjoint X S)
  have vs : V.card=n-3 := by simp [V,card_sdiff_of_subset,sz]
  have far : G.card ≤ (n-3).choose d := by
    rw [←vs]
    apply franklPach_on V
    · exact fun X h x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp h).2 hx⟩
    · exact fun X h => uni X (mem_filter.mp h).1
    · intro X h
      obtain ⟨W,m⟩ := missing X (mem_filter.mp h).1
      exact ⟨W,m.1,fun Z z => m.2 Z (mem_filter.mp z).1⟩
  have near : H.card ≤ (n-3).choose (d-2) := by
    let U := ((univ : Finset (Fin n)).powersetCard (d+1)).filter (S⊆·)
    have sub : H⊆U := by
      intro X x
      obtain ⟨xf,nodis⟩ := mem_filter.mp x
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,uni X xf⟩,(dich X xf).resolve_left nodis⟩
    simpa only [U,card_filter_powersetCard_subset _ _ _ (subset_univ S) (by omega : S.card≤d+1),
      sz,card_univ,Fintype.card_fin,show d+1-3=d-2 by omega] using card_le_card sub
  have increase := Nat.choose_le_succ_of_lt_half_left (by omega : d-2<(n-3)/2)
  rw [show d-2+1=d-1 by omega] at increase
  have all_ : G.card+H.card=F.card := card_filter_add_card_filter_not ..
  have pascal (a : ℕ) : (a+1).choose d=a.choose (d-1)+a.choose d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    exact Nat.choose_succ_succ ..
  have p := pascal (n-3)
  have q := pascal (n-2)
  rw [show n-3+1=n-2 by omega] at p
  rw [show n-2+1=n-1 by omega] at q
  have monot := Nat.choose_le_choose (d-1) (show n-3≤n-2 by omega)
  have bound : F.card+(n-3).choose (d-1) ≤ (n-1).choose d := by omega
  have castBound := (Nat.cast_le (α:=ℝ)).mpr bound
  rw [Nat.cast_add] at castBound
  have gap : (n:ℝ)^(d-1)/B ≤ (n-3).choose (d-1) := gap_binomial hd hn
  rw [one_div,inv_mul_eq_div]
  linarith only [castBound,gap]

end
end SmallVC
