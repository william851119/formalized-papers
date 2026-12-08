import HypergraphJoints.AxisMultiplicity
import HypergraphJoints.JointBounds

namespace HypergraphJoints.Axis.Axes
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)]
    {w : Fin r → ℝ} (hw : S.pattern.Covers (S.weights w)) (hd : 0 < d)

include hw hd in
/-- Equation (6.1) for integer-valued functions. The cardinality counts flat copies
and the sum runs over the entire coordinate grid, including zero products. -/
theorem equation6_1 (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) (wp : ∀ i, 0 < w i)
    (key : Pattern.KeyInequality (S.grid f) (S.weights w)) :
    (∑ x : (j : Fin d) → V j, ∏ i, (f i (S.restrict x i) : ℝ) ^ w i) ≤
      S.pattern.jointConstant (S.weights w) * ∏ i, (∑ y, (f i y : ℝ)) ^ w i := by
  have bound := Pattern.multiplicityBound_of_allocation (S.grid f) hw hd key
  have first := sum_le_sum (s := (univ : Finset (S.Supported f)))
    (fun x _ => S.product_le_multiplicity f hw x)
  have both := first.trans bound
  simp only [S.copies_card, Nat.cast_sum, S.subtotal] at both
  apply le_trans _ both
  apply le_of_eq
  let live (x : (i : Fin d) → V i) := ∀ j, 0 < f j (S.restrict x j)
  rw [←Finset.sum_subtype (univ.filter live) (fun x => by simp [live])
    (fun x => ∏ i, (f i (S.restrict x i) : ℝ) ^ w i), Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases mem : ∀ i, 0 < f i (S.restrict x i)
  · simp [mem]
  · push Not at mem
    obtain ⟨i,hi⟩ := mem
    have zero : f i (S.restrict x i) = 0 := Nat.eq_zero_of_le_zero hi
    have none : ¬ ∀ j, 0 < f j (S.restrict x j) := fun h => by simpa [zero] using h i
    simp only [none,ite_false]
    exact prod_eq_zero (mem_univ i) (by rw [zero,Nat.cast_zero,zero_rpow (wp i).ne'])

end
end HypergraphJoints.Axis.Axes
