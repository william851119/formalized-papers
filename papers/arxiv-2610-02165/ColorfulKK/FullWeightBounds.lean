import ColorfulKK.TriangleDeficit

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem lemma6_5c_global (hr : 3≤r) (sym : G.Symmetric P) :
    |(fullWeights G P).mass 0-1/((r:ℝ)-1)^2|≤4*slack G P ∧
    |(fullWeights G P).mass 1-((r:ℝ)-2)/((r:ℝ)-1)^2|≤4*slack G P ∧
    |(fullWeights G P).mass 2-((r:ℝ)-2)/((r:ℝ)-1)|≤4*slack G P := by
  by_cases small : slack G P≤1/2
  · exact lemma6_5c G P hr sym small
  have rp : (3:ℝ)≤r := by exact_mod_cast hr
  have dp : (0:ℝ)<(r:ℝ)-1 := by linarith
  have np : (0:ℝ)<(r:ℝ)-2 := by linarith
  have sq := sq_pos_of_pos dp
  have cap (i : Fin 3) (t : ℝ) (non : 0≤t) (one : t≤1) : |(fullWeights G P).mass i-t|≤4*slack G P := by
    have a := (fullWeights G P).nonneg i
    have b : (fullWeights G P).mass i≤1 := (single_le_sum (f:=(fullWeights G P).mass) (fun j _=>(fullWeights G P).nonneg j) (mem_univ i)).trans_eq (fullWeights G P).total
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨cap 0 _ (by positivity) ((div_le_one sq).mpr (by nlinarith)),cap 1 _ (by positivity) ((div_le_one sq).mpr (by nlinarith)),cap 2 _ (by positivity) ((div_le_one dp).mpr (by linarith))⟩

end
end ColorfulKK.Triangle
