import HypergraphJoints.AxisCounting
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace HypergraphJoints.Axis.Axes
open Finset CliquePowers.Entropy Real
open scoped Classical
noncomputable section
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)] {w : Fin r → ℝ}

def transpose {I J : Type*} (X : I → Type*) : ((i : I) → J → X i) ≃ (J → (i : I) → X i) :=
  ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩

/-- Equation (6.2) uses the tensor product of the original functions on n samples. -/
def tensor (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) (n : ℕ) (i : Fin r)
    (x : S.Fiber (V := fun j => Fin n → V j) i) : ℕ :=
  ∏ j, f i (fun k => x k j)

private theorem tensor_sum (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) (n : ℕ) (i : Fin r) :
    (∑ x, (S.tensor f n i x : ℝ)) = (∑ y, (f i y : ℝ)) ^ n := by
  simp only [tensor, Nat.cast_prod]
  rw [←Equiv.sum_comp (transpose (J := Fin n) (fun j : S.coords i => V j)).symm]
  change (∑ z : Fin n → S.Fiber i, ∏ j, (f i (z j) : ℝ)) = _
  rw [←Fintype.prod_sum (fun (_ : Fin n) (z : S.Fiber i) => (f i z : ℝ))]
  simp

private theorem tensor_left (f : (i : Fin r) → S.Fiber (V := V) i → ℕ) (n : ℕ) :
    (∑ x, ∏ i, (S.tensor f n i (S.restrict x i) : ℝ) ^ w i) =
      (∑ x, ∏ i, (f i (S.restrict x i) : ℝ) ^ w i)^n := by
  rw [←Equiv.sum_comp (transpose (J := Fin n) V).symm]
  change (∑ x : Fin n → (j : Fin d) → V j, ∏ i, ((∏ j, f i (S.restrict (x j) i) : ℕ) : ℝ) ^ w i) = _
  simp only [Nat.cast_prod]
  have power (x : Fin n → (j : Fin d) → V j) (i : Fin r) :
      (∏ j, (f i (S.restrict (x j) i) : ℝ)) ^ w i =
        ∏ j, (f i (S.restrict (x j) i) : ℝ) ^ w i :=
    (Real.finsetProd_rpow univ _ (fun _ _ => Nat.cast_nonneg _) _).symm
  simp_rw [power]
  have swap (x : Fin n → (j : Fin d) → V j) :
      (∏ i, ∏ j, (f i (S.restrict (x j) i) : ℝ) ^ w i) =
        ∏ j, ∏ i, (f i (S.restrict (x j) i) : ℝ) ^ w i := prod_comm
  simp_rw [swap]
  rw [←Fintype.prod_sum (fun (_ : Fin n) (x : (j : Fin d) → V j) =>
    ∏ i, (f i (S.restrict x i) : ℝ) ^ w i)]
  simp

theorem integer_finner (f : (i : Fin r) → S.Fiber (V := V) i → ℕ)
    (hw : S.pattern.Covers (S.weights w)) (hd : 0 < d) (wp : ∀ i, 0 < w i)
    (key : ∀ n, Pattern.KeyInequality (S.grid (S.tensor f n)) (S.weights w)) :
    (∑ x, ∏ i, (f i (S.restrict x i) : ℝ) ^ w i) ≤ ∏ i, (∑ y, (f i y : ℝ)) ^ w i := by
  apply remove_product_constant (c := S.pattern.jointConstant (S.weights w))
    (prod_nonneg fun i _ => rpow_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) _)
  intro n
  have h := S.equation6_1 hw hd (S.tensor f n) wp (key n)
  rw [S.tensor_left] at h
  simp_rw [S.tensor_sum] at h
  rw [←prod_pow]
  have flip (i : Fin r) : ((∑ y, (f i y : ℝ)) ^ n) ^ w i = ((∑ y, (f i y : ℝ)) ^ w i) ^ n := by
    rw [←rpow_natCast_mul (sum_nonneg fun _ _ => Nat.cast_nonneg _) n,
      mul_comm, rpow_mul_natCast (sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  simpa only [flip] using h

end
end HypergraphJoints.Axis.Axes
