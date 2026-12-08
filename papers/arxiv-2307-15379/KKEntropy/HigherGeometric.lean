import KKEntropy.InducedJoints
import KKEntropy.Joints.ColoredLines

namespace KKEntropy.Higher
open Finset
open scoped Classical
noncomputable section

/-- The geometric proof of the colored simplex count. Each colored face
gives a line in the coefficient chart and each rainbow simplex a multijoint. -/
theorem colored_factorial_geometric {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2≤d)
    (C : Coloring V d) : ((cliques C).card:ℝ)^(d-1) ≤ d.factorial*∏i,((edges C i).card:ℝ) := by
  let t := Induced.parameters V
  simpa only [Fintype.card_coe] using KKEntropy.Joints.colored_lines hd (Induced.configuration C t)
    (Induced.configuration_color C t)

/-- Theorem 3.4 via the paper's generically induced configuration and
the independently proved multijoints bound. -/
theorem theorem3_4_geometric {d : ℕ} (hd : 2≤d) : κ d ≤ d.factorial := by
  by_cases ne : (ratios d).Nonempty
  · apply csSup_le ne
    rintro x ⟨V,inst,dec,C,hn,rfl⟩
    apply (div_le_iff₀ (prod_pos (fun i _ => Nat.cast_pos.mpr (card_pos.mpr (hn i))))).mpr
    exact colored_factorial_geometric hd C
  · rw [κ,Set.not_nonempty_iff_eq_empty.mp ne,Real.sSup_empty]
    positivity

end
end KKEntropy.Higher
