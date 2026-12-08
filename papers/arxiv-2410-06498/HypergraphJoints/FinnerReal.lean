import HypergraphJoints.FinnerTensor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace HypergraphJoints.Axis.Axes
open Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)] {w : Fin r → ℝ}

/-- The finite sums are homogeneous in each row. Rescale all integer-valued rows
and then approximate each nonnegative real entry by floors on a common mesh. -/
theorem real_finner_of_integer (f : (i : Fin r) → S.Fiber (V := V) i → ℝ)
    (nn : ∀ i y, 0 ≤ f i y) (wp : ∀ i, 0 < w i)
    (integer : ∀ g : (i : Fin r) → S.Fiber (V := V) i → ℕ,
      (∑ x, ∏ i, (g i (S.restrict x i) : ℝ) ^ w i) ≤ ∏ i, (∑ y, (g i y : ℝ)) ^ w i) :
    (∑ x, ∏ i, (f i (S.restrict x i)) ^ w i) ≤ ∏ i, (∑ y, f i y) ^ w i := by
  let g (n : ℕ) (i : Fin r) (y : S.Fiber i) := ⌊f i y * n⌋₊
  let h (n : ℕ) (i : Fin r) (y : S.Fiber i) := (g n i y : ℝ) / n
  have tend (i : Fin r) (y : S.Fiber i) : Tendsto (fun n => h n i y) atTop (𝓝 (f i y)) :=
    (tendsto_nat_floor_mul_div_atTop (nn i y)).comp tendsto_natCast_atTop_atTop
  have bound (n : ℕ) : (∑ x, ∏ i, h n i (S.restrict x i) ^ w i) ≤
      ∏ i, (∑ y, h n i y) ^ w i := by
    let c := ∏ i, (n : ℝ) ^ w i
    have cn : 0 ≤ c := prod_nonneg fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _
    have b := div_le_div_of_nonneg_right (integer (g n)) cn
    have vertex (x : (j : Fin d) → V j) : (∏ i, h n i (S.restrict x i) ^ w i) =
        (∏ i, (g n i (S.restrict x i) : ℝ) ^ w i) / c := by
      simp only [h, div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg n), prod_div_distrib,c]
    have color (i : Fin r) : (∑ y, h n i y) ^ w i =
        (∑ y, (g n i y : ℝ)) ^ w i / (n : ℝ) ^ w i := by
      rw [show (∑ y, h n i y) = (∑ y, (g n i y : ℝ)) / n from (sum_div ..).symm]
      exact div_rpow (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg n) _
    simp only [vertex,color,←sum_div,prod_div_distrib]
    exact b
  refine le_of_tendsto_of_tendsto' (b := atTop (α := ℕ)) ?_ ?_ bound
  · apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetProd
    intro i _
    exact (tend i (S.restrict x i)).rpow_const (Or.inr (wp i).le)
  · apply tendsto_finsetProd
    intro i _
    exact (tendsto_finsetSum _ (fun y _ => tend i y)).rpow_const (Or.inr (wp i).le)

end
end HypergraphJoints.Axis.Axes
