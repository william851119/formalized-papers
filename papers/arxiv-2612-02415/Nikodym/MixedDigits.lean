import Mathlib.Algebra.BigOperators.Fin
import Nikodym.CoefficientBox
import Mathlib.Tactic.Linarith

/-! Mixed-radix digits in the coefficient lattice from §3 of arXiv:2612.02415v1. -/

open scoped BigOperators

namespace Nikodym

variable {ι M : Type*} [AddCommGroup M]

/-- The weight of digit i is the product of all later radices. -/
def digitWeight {k : ℕ} (rad : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ j : Fin k, if i < j then rad j else 1

/-- The source's weighted sum in the original additive group. -/
def digitMap {k : ℕ} (rad : Fin k → ℕ) (w : Fin k → M) : M :=
  ∑ i, digitWeight rad i • w i

private theorem weight_last {n : ℕ} (rad : Fin (n+1) → ℕ) : digitWeight rad (Fin.last n) = 1 := by
  simp [digitWeight, fun j : Fin (n+1) ↦ not_lt.mpr (Fin.le_last j)]

private theorem weight_castSucc {n : ℕ} (rad : Fin (n+1) → ℕ) (i : Fin n) :
    digitWeight rad i.castSucc = digitWeight (rad ∘ Fin.castSucc) i * rad (Fin.last n) := by
  rw [digitWeight, Fin.prod_univ_castSucc]
  simp [digitWeight, Fin.castSucc_lt_last]

/-- Removing the least significant digit gives the usual quotient/remainder recurrence. -/
theorem digitMap_split {n : ℕ} (rad : Fin (n+1) → ℕ) (w : Fin (n+1) → M) :
    digitMap rad w = rad (Fin.last n) • digitMap (rad ∘ Fin.castSucc) (w ∘ Fin.castSucc) + w (Fin.last n) := by
  rw [digitMap, Fin.sum_univ_castSucc, weight_last, one_smul, digitMap, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_castSucc, Nat.mul_comm, mul_smul]
  rfl

private theorem small_divisible {r : ℕ} {a b : ℤ}
    (ha : |(a : ℝ)| ≤ ((r : ℝ)-1)/2) (hb : |(b : ℝ)| ≤ ((r : ℝ)-1)/2)
    (hd : (r : ℤ) ∣ a-b) : a=b := by
  by_contra hn
  have hab := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hn)
  have hi : (r : ℤ) ≤ |a-b| := by simpa using (Int.ofNat_le.mpr hab)
  have hreal : (r : ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast hi
  have hupper := hreal.trans (abs_sub (a : ℝ) (b : ℝ))
  linarith

private theorem digit_scalar_injective {k : ℕ} (rad : Fin k → ℕ) (hr : ∀ i, 0 < rad i)
    (u v : Fin k → ℤ) (hu : ∀ i, |(u i : ℝ)| ≤ ((rad i : ℝ)-1)/2)
    (hv : ∀ i, |(v i : ℝ)| ≤ ((rad i : ℝ)-1)/2) (h : digitMap rad u = digitMap rad v) : u=v := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let j := Fin.last n
    let U := digitMap (rad ∘ Fin.castSucc) (u ∘ Fin.castSucc)
    let V := digitMap (rad ∘ Fin.castSucc) (v ∘ Fin.castSucc)
    rw [digitMap_split rad u, digitMap_split rad v] at h
    change (rad j : ℤ) * U + u j = (rad j : ℤ) * V + v j at h
    have hd : (rad j : ℤ) ∣ u j - v j := ⟨V-U, by nlinarith only [h]⟩
    have hj := small_divisible (hu j) (hv j) hd
    have hnz : (rad j : ℤ) ≠ 0 := by exact_mod_cast (hr j).ne'
    have he : U = V := mul_left_cancel₀ hnz (add_right_cancel (hj ▸ h))
    have heq := ih (rad ∘ Fin.castSucc) (fun i ↦ hr i.castSucc) (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
      (fun i ↦ hu i.castSucc) (fun i ↦ hv i.castSucc) he
    funext i
    exact Fin.lastCases hj (fun t ↦ congrFun heq t) i

theorem repr_digitMap {k : ℕ} (B : Module.Basis ι ℤ M) (rad : Fin k → ℕ) (w : Fin k → M) (j : ι) :
    B.repr (digitMap rad w) j = digitMap rad (fun i ↦ B.repr (w i) j) := by
  simp [digitMap, Finsupp.finset_sum_apply]

/-- Mixed-digit representation in any integral basis, in particular the square-root monomial basis. -/
theorem mixed_digit_injective {k : ℕ} (B : Module.Basis ι ℤ M) (rad : Fin k → ℕ) (hr : ∀ i, 0 < rad i) :
    Set.InjOn (digitMap rad) {w : Fin k → M | ∀ i, w i ∈ coeffBox B (((rad i : ℝ)-1)/2)} := by
  intro u hu v hv h
  funext i
  apply B.repr.injective
  ext j
  have heq := congrArg (fun x ↦ B.repr x j) h
  simp only [repr_digitMap] at heq
  exact congrFun (digit_scalar_injective rad hr _ _ (fun t ↦ hu t j) (fun t ↦ hv t j) heq) i

end Nikodym
