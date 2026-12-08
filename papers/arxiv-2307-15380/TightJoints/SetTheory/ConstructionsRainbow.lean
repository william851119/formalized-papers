import TightJoints.SetTheory.ConstructionsBounds
import KKEntropy.HigherInduction
import KKEntropy.HigherLower

namespace TightJoints.SetTheory
open KKEntropy.Higher Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rainbow simplex gives one incident facet of each prescribed color. -/
theorem rainbow_system {r : ℕ} (color : Coloring V r) :
    JointSystem (fun _ : Fin r => 1) (fun _ => 1) 0 (cliques color) (edges color) := by
  have dim : dimension (fun _ : Fin r=>1) (fun _=>1)=r := by simp [dimension]
  refine ⟨fun i E h => by simpa [dim] using ((mem_edges ..).mp h).1,?_⟩
  intro P mem
  let label := labels color mem
  have missing (i) : P\P.erase (label i).val={(label i).val} := by
    ext v
    by_cases eq : v=(label i).val
    · subst v; simp [(label i).property]
    · simp [eq]
  refine ⟨by simpa [dim] using cliques_uniform color P mem,fun a => P.erase (label a.1).val,fun a => ?_,?_⟩
  · refine ⟨(mem_edges ..).mpr ⟨?_,labels_color ..⟩,erase_subset ..,by rw [missing]; simp⟩
    rw [card_erase_of_mem (label a.1).property,cliques_uniform color P mem]
  · rintro ⟨i,a⟩ ⟨j,b⟩ ne
    simp only [missing,disjoint_singleton_left,mem_singleton]
    intro eq
    obtain rfl := label.injective (Subtype.ext eq)
    exact ne (congrArg (Sigma.mk i) (Subsingleton.elim _ _))

theorem rainbow_constant_le {r : ℕ} {C : ℝ} (bound : Admissible (fun _ : Fin r => 1) (fun _=>1) C) :
    κ r≤C^(r-1) := by
  apply csSup_le ⟨1,one_mem_ratios r⟩
  rintro v ⟨W,_,_,color,live,rfl⟩
  apply (div_le_iff₀ (prod_pos (fun i _ => Nat.cast_pos.mpr (card_pos.mpr (live i))))).mpr
  simpa [order,faceProduct] using bound.2 W _ _ (rainbow_system color)

/-- The odd- and even-dimensional lower bounds from [5, Theorem 3.6]. -/
theorem colored_lines_lower {r : ℕ} (hr : 2≤r) {C : ℝ}
    (bound : Admissible (fun _ : Fin r => 1) (fun _=>1) C) :
    (if Odd r then (2:ℝ)^r/(r+1) else (2:ℝ)^(r-1)/r)^(((r-1:ℕ):ℝ)⁻¹)≤C := by
  let z := if Odd r then (2:ℝ)^r/(r+1) else (2:ℝ)^(r-1)/r
  have nn : 0≤z := by dsimp [z]; split <;> positivity
  have h : z≤C^(r-1) := (theorem3_6 hr).trans (rainbow_constant_le bound)
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg nn _) bound.1 (by omega : r-1≠0)).mp
  simpa only [Real.rpow_inv_natCast_pow nn (by omega : r-1≠0)] using h

/-- The simple-colored set systems in [5, Theorem 1.1] have constant √2.
Each color class comprises precisely the facets of that color. -/
theorem simple_triangle_constant (color : Coloring V 3) :
    ((cliques color).card:ℝ) ≤ Real.sqrt 2 * Real.sqrt (∏i:Fin 3,((edges color i).card:ℝ)) := by
  have nn : 0≤∏i:Fin 3,((edges color i).card:ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt nn]
  have h := link_count 3 (by decide) color
  norm_num [linkConstant,prod_range_succ] at h
  exact h

end
end TightJoints.SetTheory
