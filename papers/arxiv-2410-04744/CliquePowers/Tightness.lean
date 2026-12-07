import CliquePowers.GraphOptimum
import CliquePowers.CompleteCopies
import Mathlib.Tactic.NormNum

namespace CliquePowers

open Finset
noncomputable section

private theorem triangle_ratio (x : ℝ) (hx : 2<x) :
    graphRatio 3 4 x = (x-2)/(6*(x-1)^3) := by
  rw [graphRatio,realChoose]
  norm_num [falling,prod_range_succ,Real.rpow_natCast]
  field_simp [show x≠0 by linarith,show x-1≠0 by linarith]

/-- The real constant in Theorem 10(ii) at (t,r,j,p)=(3,2,1,4). -/
theorem triangle_real_optimum :
    hyperRatio 3 2 1 4 (5/2) = 2/81 ∧
    ∀ x : ℝ, 2<x → hyperRatio 3 2 1 4 x ≤ 2/81 := by
  rw [hyperRatio_graph]
  constructor
  · rw [triangle_ratio _ (by norm_num)]; norm_num
  · intro x hx
    rw [triangle_ratio x hx]
    have hd : 0<x-1 := by linarith
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith [mul_nonneg (sq_nonneg (2*x-5)) (show 0≤3*x+6 by linarith)]

theorem triangle_integer_optimum :
    graphRatio 3 4 3 = 1/48 ∧ NatMaximum (graphRatio 3 4) 3 3 := by
  have h3 : graphRatio 3 4 3 = 1/48 := by rw [triangle_ratio _ (by norm_num)]; norm_num
  refine ⟨h3,le_rfl,?_⟩
  intro v hv
  have hv' : (3:ℝ)≤v := by exact_mod_cast hv
  rw [show ((3:ℕ):ℝ)=3 by norm_num,h3,triangle_ratio _ (by linarith)]
  have hd : 0<(v:ℝ)-1 := by linarith
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith [mul_nonneg (show 0≤(v:ℝ)-3 by linarith) (show 0≤(v:ℝ)^2-5 by nlinarith)]

/-- The real upper bound in this graph specialization exceeds the exact attainable constant. -/
theorem triangle_tightness_gap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (cliqueCount G 3 : ℝ) ≤ (1/48)*degreePower G 4 ∧
    (∀ q : ℕ, (cliqueCount (completeCopies q 3) 3 : ℝ) =
      (1/48)*degreePower (completeCopies q 3) 4) ∧ (1/48 : ℝ)<2/81 := by
  obtain ⟨val,hu⟩ := triangle_integer_optimum
  constructor
  · have h := neighborhood_ratio_bound G (k:=2) (s:=3) (p:=4) (by decide) hu.1 hu.2
    norm_num [val] at h ⊢
    exact h
  refine ⟨fun q => ?_, by norm_num⟩
  rw [completeCopies_degreePower,completeCopies_cliqueCount _ _ _ (by decide)]
  norm_num
  ring

/-- On the graph specialization, a nonintegral real maximizer gives a
strict gap from the best integer coefficient in Theorem 3(ii). -/
theorem nonintegral_graph_gap {t : ℕ} (ht : 0<t) {p s : ℝ}
    (peak : Peak (graphRatio t p) ((t:ℝ)-1) s) (nonintegral : ∀ v : ℕ,(v:ℝ)≠s) :
    ∃ u : ℕ, NatMaximum (graphRatio t p) t u ∧ graphRatio t p u < graphRatio t p s := by
  obtain ⟨u,hu,_⟩ := peak.integer_max ht
  have le : (t:ℝ)≤u := by exact_mod_cast hu.1
  refine ⟨u,hu,?_⟩
  rcases lt_or_gt_of_ne (nonintegral u) with lt|gt
  · exact peak.increasing ⟨by linarith,lt.le⟩ ⟨peak.interior,le_rfl⟩ lt
  · exact peak.decreasing (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr gt.le) gt

/-- Unrestricted fixed-parameter sharpness in the triangle specialization
would require positive-mass graphs arbitrarily close to the real coefficient. -/
def UnrestrictedTriangleSharpness : Prop := by
  classical
  exact ∀ ε : ℝ, 0<ε → ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0<degreePower G 4 ∧
    (2/81-ε)*degreePower G 4 < (cliqueCount G 3:ℝ)

theorem not_unrestrictedTriangleSharpness : ¬UnrestrictedTriangleSharpness := by
  classical
  intro h
  obtain ⟨n,G,_,better⟩ := h (2/81-1/48) (by norm_num)
  ring_nf at better
  have bound := (triangle_tightness_gap G).1
  linarith

end
end CliquePowers
