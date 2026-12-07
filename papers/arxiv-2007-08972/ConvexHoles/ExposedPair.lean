import ConvexHoles.PerspectiveHull

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- A nonvertex in a finite set cannot be on
either side of a supporting line through another generator. -/
theorem inner_has_positive_height {d : ℕ} {A : Finset (Space d)} {c u : Space d}
    (hc : c∈A) (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (cu : c≠u) (h : Space d →ᵃ[ℝ] ℝ) (hc₀ : h c=0) (hu₀ : h u=0)
    (zero : ∀x∈A,h x=0 → x=c ∨ x=u) : ∃x∈A,0<h x := by
  by_contra! weak
  let C : Set (Space d) := {x | x=u ∨ h x<0}
  have convex : Convex ℝ C := by
    apply convex_iff_openSegment_subset.mpr
    intro p hp q hq y hy
    obtain ⟨a,b,apos,bpos,sum,rfl⟩ := hy
    have combo : h (a • p+b • q)=a*h p+b*h q := by
      rw [show a=1-b by linarith,←AffineMap.lineMap_apply_module,h.apply_lineMap,AffineMap.lineMap_apply_module]
      rfl
    change p=u ∨ h p<0 at hp
    change q=u ∨ h q<0 at hq
    rcases hp with rfl|hp <;> rcases hq with rfl|hq
    · exact Or.inl (by rw [←add_smul,sum,one_smul])
    all_goals apply Or.inr; rw [combo]
    · simp only [hu₀,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg bpos hq
    · simp only [hu₀,mul_zero,add_zero]
      exact mul_neg_of_pos_of_neg apos hp
    · exact add_neg (mul_neg_of_pos_of_neg apos hp) (mul_neg_of_pos_of_neg bpos hq)
  have sub : (A.erase c : Set (Space d))⊆C := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    by_cases eq : x=u
    · exact Or.inl eq
    · exact Or.inr (lt_of_le_of_ne (weak x mem) (fun h => (zero x mem h).elim ne eq))
  have cin := convexHull_min sub convex (not_not.mp (fun neg => inner ((extreme_iff_not_in_erase hc).mpr neg)))
  exact cin.elim cu (fun no => no.ne hc₀)

end
end ConvexHoles
