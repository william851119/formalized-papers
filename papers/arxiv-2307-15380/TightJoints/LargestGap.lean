import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TightJoints.GapEnergy
open Finset
open scoped Classical
noncomputable section
variable {S : Type*} [Fintype S]

/-- An adjacent gap in the ordered scores controls their entire spread. -/
theorem largest_gap (f : S → ℝ) {p q : S} (sep : f p < f q) :
    ∃ lo hi : ℝ, lo < hi ∧ (∃ s, f s = lo) ∧ (∃ s, f s = hi) ∧
      (∀ s, f s ≤ lo ∨ hi ≤ f s) ∧
      ∀ u v, f u - f v ≤ (Fintype.card S : ℝ)*(hi-lo) := by
  let T := univ.image f
  have mem (s : S) : f s ∈ T := mem_image_of_mem _ (mem_univ _)
  have pair : ({f p,f q}:Finset ℝ) ⊆ T := insert_subset (mem p) (singleton_subset_iff.mpr (mem q))
  have two : 2≤T.card := by simpa [sep.ne] using card_le_card pair
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.card≠0)
  have pos : 0<k := by omega
  let g := T.orderEmbOfFin hk
  let Δ (i : Fin k) := g i.succ - g i.castSucc
  haveI : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  obtain ⟨j,_,maximal⟩ := exists_max_image univ Δ univ_nonempty
  have dist : g j.castSucc < g j.succ := g.strictMono Fin.castSucc_lt_succ
  have surj (s : S) : ∃ i, g i = f s := by
    change f s ∈ Set.range (T.orderEmbOfFin hk)
    rw [range_orderEmbOfFin]
    exact mem s
  have realize (i : Fin (k+1)) : ∃ s, f s=g i := by
    have hi : g i∈T := (T.orderIsoOfFin hk i).property
    obtain ⟨s,_,eq⟩ := mem_image.mp hi
    exact ⟨s,eq⟩
  refine ⟨_,_,dist,realize _,realize _,?_,?_⟩
  · intro s
    obtain ⟨i,eq⟩ := surj s
    rw [←eq]
    by_cases h : i≤j.castSucc
    · exact Or.inl (g.monotone h)
    · have strict : j.val < i.val := lt_of_not_ge h
      exact Or.inr (g.monotone (show j.succ ≤ i from strict))
  · have diff : ∑ i, Δ i = g (Fin.last k) - g 0 := by
      dsimp only [Δ]
      rw [sum_sub_distrib]
      linarith only [Fin.sum_univ_succ (g : Fin (k+1) → ℝ),
        Fin.sum_univ_castSucc (g : Fin (k+1) → ℝ)]
    have spread : g (Fin.last k) - g 0 ≤ (k:ℝ)*Δ j := by
      rw [←diff]
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) (fun i hi => maximal i hi))
    have card : k ≤ Fintype.card S := by
      have t := card_image_le (s:=(univ:Finset S)) (f:=f)
      change T.card ≤ _ at t
      rw [card_univ,hk] at t
      omega
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr card) (sub_nonneg.mpr dist.le)
    intro u v
    obtain ⟨i,ei⟩ := surj u
    obtain ⟨l,el⟩ := surj v
    rw [←ei,←el]
    exact ((sub_le_sub (g.monotone (Fin.le_last i)) (g.monotone (Fin.zero_le l))).trans spread).trans b

end
end TightJoints.GapEnergy
