import Nikodym.DenseCut
import Nikodym.SparsePolynomial

/-! Joining the sparse and dense branches of the cutting-polynomial argument. -/

namespace Nikodym
open MvPolynomial

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] [Infinite E] {d : ℕ}

theorem cut_from_hilbert_bounds (V : Set (Fin d → E)) [(vanishingIdeal V).IsPrime]
    (P : Finset (Fin d → K)) (M : MatchingIn V P) {r e : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (he : 0 < e)
    (hdim : ↑r = Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V))
    (upper : ∀ t, hilbertFunctionNat (vanishingIdeal V) t ≤ e*t^r+r)
    (lower : ∀ x ∈ V, ∀ n : ℕ, 0<n → (n+r-1).choose r ≤ hilbertSamuelNat (vanishingIdeal V) x n) :
    ∃ f : GridPolynomial E d, f.totalDegree * P.card ≤
      (2*denseConstant d+d^d+d)*e*Fintype.card K^(r+1) ∧
      (∃ x ∈ V, eval x f ≠ 0) ∧
      ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  classical
  let q := Fintype.card K
  let C := denseConstant d
  have hq : 1 ≤ q := Fintype.card_pos
  have hC : 0 < C := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  by_cases dense : C*e*q^(r-1) ≤ P.card
  · obtain ⟨f, hf, hV, hL⟩ := dense_cut_from_hilbert V P M he (by omega) hrd
      ((Nat.mul_pos (Nat.mul_pos hC he) (Nat.pow_pos hq)).trans_le dense) dense upper lower
    refine ⟨f, hf.trans ?_, hV, hL⟩
    gcongr
    omega
  · have h₂ : 2 ≤ Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) := by rw [← hdim]; exact_mod_cast hr
    obtain ⟨f, hf, hV, hL⟩ := sparse_line_polynomial (K := K) V h₂
    refine ⟨f, ?_, hV, fun p => hL _ _⟩
    have hpow : q^(r+1) = q^(r-1)*q^2 := by rw [← pow_add]; congr 1; omega
    have hqq : q ≤ q^2 := by simpa [sq] using Nat.mul_le_mul_left q hq
    calc
      f.totalDegree * P.card ≤ (q^2+q^2)*(C*e*q^(r-1)) :=
        Nat.mul_le_mul (hf.trans (Nat.add_le_add_left hqq _)) (Nat.le_of_not_ge dense)
      _ = 2*C*e*q^(r+1) := by rw [hpow]; ring
      _ ≤ _ := by gcongr; omega

end Nikodym
