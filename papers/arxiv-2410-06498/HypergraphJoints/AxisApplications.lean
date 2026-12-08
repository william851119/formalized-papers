import HypergraphJoints.AxisShearer
import HypergraphJoints.FinnerReal

namespace HypergraphJoints.Axis.Axes
open Finset Real CliquePowers.Entropy KKEntropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)] {w : Fin r → ℝ}

/-- Theorem 1.16 from the allocations on the axis-parallel grids of §6.1. -/
theorem theorem1_16_of_keys (f : (i : Fin r) → S.Fiber (V := V) i → ℝ) (nn : ∀ i y, 0 ≤ f i y)
    (wp : ∀ i, 0 < w i) (cover : ∀ j, 1 ≤ ∑ i, if j ∈ S.coords i then w i else 0) (hd : 0 < d)
    (key : ∀ (g : (i : Fin r) → S.Fiber (V := V) i → ℕ) (n : ℕ),
      Pattern.KeyInequality (S.grid (S.tensor g n)) (S.weights w)) :
    (∑ x, ∏ i, f i (S.restrict x i) ^ w i) ≤ ∏ i, (∑ y, f i y) ^ w i :=
  S.real_finner_of_integer f nn wp (fun g =>
    S.integer_finner g (S.covers (fun i => (wp i).le) cover) hd wp (key g))

/-- Theorem 1.17 in bits, obtained from geometric Shearer by independent copies. -/
theorem theorem1_17_of_keys {Ω : Type*} [Fintype Ω] (μ : Law Ω) (X : Ω → (j : Fin d) → V j)
    (wp : ∀ i, 0 < w i) (cover : ∀ j, 1 ≤ ∑ i, if j ∈ S.coords i then w i else 0) (hd : 0 < d)
    (key : ∀ n : ℕ, S.repeatedKey V w (Fin n)) :
    bits (push μ X) ≤ ∑ i, w i * bits (push μ (fun a (j : S.coords i) => X a j)) := by
  simp only [bits,←mul_div_assoc,←sum_div]
  exact div_le_div_of_nonneg_right
    (S.shearer_of_axis_keys (S.covers (fun i => (wp i).le) cover) hd μ X key) (log_nonneg (by norm_num))

end
end HypergraphJoints.Axis.Axes
