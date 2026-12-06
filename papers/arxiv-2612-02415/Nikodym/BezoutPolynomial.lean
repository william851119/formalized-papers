import Nikodym.HilbertAsymptotics
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.EraseLead

/-! The numerical Bézout bound obtained by comparing the top noncanceling coefficients
in a shifted filtration inequality. -/

open Polynomial
open scoped BigOperators
namespace Nikodym

private theorem coeff_shift_at_bound (H : Polynomial ℚ) (c : ℚ) (r : ℕ) (bound : H.natDegree ≤ r) :
    (taylor c H).coeff r = H.coeff r := by
  rcases lt_or_eq_of_le bound with lt | eq
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using lt : (taylor c H).natDegree < r),
      coeff_eq_zero_of_natDegree_lt lt]
  · rw [← eq, coeff_taylor_natDegree, coeff_natDegree]

private theorem coeff_shift_below_top (H : Polynomial ℚ) (c : ℚ) (r : ℕ) (deg : H.natDegree = r+1) :
    (taylor c H).coeff r = H.eraseLead.coeff r + H.leadingCoeff*c*(r+1) := by
  have below : H.eraseLead.natDegree ≤ r := by simpa [deg] using H.eraseLead_natDegree_le
  conv_lhs => rw [← H.eraseLead_add_monomial_natDegree_leadingCoeff]
  rw [map_add,coeff_add,coeff_shift_at_bound _ _ _ below,taylor_monomial,coeff_C_mul,
    coeff_X_add_C_pow, deg, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
  push_cast
  ring

/-- For polynomials satisfying the component-filtration inequality, the sum of the normalized
leading coefficients is bounded by the degree of the cut times the ambient multiplicity. -/
theorem bezout_leading_coefficients {ι : Type*} (C : Finset ι) (P : ι → Polynomial ℚ)
    (H : Polynomial ℚ) (r M e : ℕ) (hd : H.natDegree = r+1) (pd : ∀ i ∈ C, (P i).natDegree = r)
    (tail : ∃ N : ℕ, ∀ n ≥ N, (∑ i ∈ C, (P i).eval ((n:ℚ)+e)) + H.eval ((n:ℚ)+M) ≤
      H.eval ((n:ℚ)+(M+e))) :
    ∑ i ∈ C, (r.factorial:ℚ)*(P i).leadingCoeff ≤ (e:ℚ)*((r+1).factorial:ℚ)*H.leadingCoeff := by
  classical
  let D := taylor ((M:ℚ)+e) H - taylor (M:ℚ) H
  let G := ∑ i ∈ C, taylor (e:ℚ) (P i)
  have ddeg : D.natDegree ≤ r := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases eq : k = r+1
    · rw [eq,← hd]
      simp [D]
    · have lt : H.natDegree < k := by omega
      simp only [D,coeff_sub,coeff_eq_zero_of_natDegree_lt (by simpa using lt : (taylor ((M:ℚ)+e) H).natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by simpa using lt : (taylor (M:ℚ) H).natDegree < k),sub_zero]
  have gdeg : G.natDegree ≤ r := natDegree_sum_le_of_forall_le _ _ (fun i hi ↦ by simp [pd i hi])
  have deg := (D.natDegree_sub_le G).trans (max_le ddeg gdeg)
  obtain ⟨N,hN⟩ := tail
  have pos := leadingCoeff_nonneg_of_nat_tail (D-G) ⟨N,by
    intro n hn
    have eq : (D-G).eval (n:ℚ) = H.eval ((n:ℚ)+(M+e))-H.eval ((n:ℚ)+M)-
        ∑ i ∈ C, (P i).eval ((n:ℚ)+e) := by simp only [D,G,eval_sub,eval_finset_sum,taylor_eval]
    rw [eq]
    linarith only [hN n hn]⟩
  have coeff : 0 ≤ (D-G).coeff r := by
    rcases lt_or_eq_of_le deg with h|h
    · rw [coeff_eq_zero_of_natDegree_lt h]
    · rwa [← h,coeff_natDegree]
  have cf (i : ι) (hi : i ∈ C) : (taylor (e:ℚ) (P i)).coeff r = (P i).leadingCoeff := by
    rw [← pd i hi,coeff_taylor_natDegree]
  rw [coeff_sub,show G.coeff r = ∑ i ∈ C, (P i).leadingCoeff by
    simp only [G,finset_sum_coeff]; exact Finset.sum_congr rfl cf] at coeff
  simp only [D,coeff_sub,coeff_shift_below_top H _ r hd] at coeff
  rw [← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have fac : (0:ℚ) ≤ r.factorial := Nat.cast_nonneg _
  have h := mul_nonneg fac coeff
  linarith only [h]

end Nikodym
