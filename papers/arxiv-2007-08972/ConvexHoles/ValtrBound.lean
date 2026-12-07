import ConvexHoles.ValtrCut
import ConvexHoles.Abstract
import ConvexHoles.CountGrowth

namespace ConvexHoles.Valtr
noncomputable section

/-- The configurations in the paper's abstract give a finite upper bound
for the set of all guaranteed hole sizes used to define h(d). -/
theorem le_guaranteedSize {d l : ℕ} (hd : 2≤d) (guarantee : GuaranteedHole d l) :
    l≤guaranteedSize d := by
  apply le_csSup (s:={k : ℕ | GuaranteedHole d k}) _ guarantee
  refine ⟨⌊4200*((4:ℝ)^d*d*Real.log d)⌋₊,?_⟩
  rintro m ⟨N,h⟩
  obtain ⟨V,v,gp,bound⟩ := arbitrarily_large_bounded_holes hd N
  obtain ⟨A,sz,hole⟩ := h V v gp
  exact Nat.le_floor (sz ▸ bound A hole)

theorem valtr_from_convex_position {d : ℕ} (hd : 2≤d) (threshold : ℕ)
    (convex : ∀ V : Finset (Space d), threshold≤V.card → GeneralPosition V →
      ∃Y⊆V,Y.card=4*d+1 ∧ ConvexPosition Y) : 2*d+1≤guaranteedSize d := by
  haveI : NeZero d := ⟨by omega⟩
  exact le_guaranteedSize hd ⟨threshold,fun V sz gp => hole_of_convex_subset gp (convex V sz gp)⟩

end
end ConvexHoles.Valtr
