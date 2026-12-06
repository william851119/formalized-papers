import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-! Leading coefficients in filtered and accumulated Hilbert functions. -/

open Polynomial Filter
open scoped fwdDiff BigOperators
namespace Nikodym

theorem leadingCoeff_nonneg_of_nat_tail (P : Polynomial ℚ)
    (tail : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P.eval (n:ℚ)) : 0 ≤ P.leadingCoeff := by
  obtain ⟨N,hN⟩ := tail
  by_cases hd : P.natDegree = 0
  · have h := hN N le_rfl
    rw [eq_C_of_natDegree_eq_zero hd, eval_C] at h
    simpa only [leadingCoeff,hd] using h
  · by_contra! hn
    have lim := (P.tendsto_atBot_of_leadingCoeff_nonpos
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)) hn.le).comp
      (tendsto_natCast_atTop_atTop (R:=ℚ))
    have ev : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) < 0 := lim.eventually (eventually_lt_atBot 0)
    obtain ⟨n,hn',hlt⟩ := ((eventually_ge_atTop N).and ev).exists
    exact hlt.not_ge (hN n hn')

theorem leadingCoeff_pos_of_nat_tail (P : Polynomial ℚ) (nonzero : P ≠ 0)
    (tail : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P.eval (n:ℚ)) : 0 < P.leadingCoeff :=
  lt_of_le_of_ne (leadingCoeff_nonneg_of_nat_tail P tail) (leadingCoeff_ne_zero.mpr nonzero).symm

/-- A lower bound by the cumulative dimension of r free parameters raises multiplicity
by at least one when the degrees agree. -/
theorem multiplicity_gap (P Q : Polynomial ℚ) (r : ℕ) (pdeg : P.natDegree = r) (qdeg : Q.natDegree = r)
    (tail : ∃ N : ℕ, ∀ n ≥ N, Q.eval (n:ℚ) + ((n+r-1).choose r : ℕ) ≤ P.eval (n:ℚ)) :
    (r.factorial:ℚ)*Q.leadingCoeff+1 ≤ (r.factorial:ℚ)*P.leadingCoeff := by
  obtain ⟨N,hN⟩ := tail
  let H := preHilbertPoly ℚ r 1
  let S := P-Q-H
  have bound : S.natDegree ≤ r := by
    exact ((P-Q).natDegree_sub_le H).trans (max_le ((P.natDegree_sub_le Q).trans
      (max_le pdeg.le qdeg.le)) (natDegree_preHilbertPoly ℚ r 1).le)
  have pos : 0 ≤ S.leadingCoeff := by
    apply leadingCoeff_nonneg_of_nat_tail
    refine ⟨max N 1,fun n hn ↦ ?_⟩
    have h1 : 1 ≤ n := (le_max_right ..).trans hn
    specialize hN n ((le_max_left ..).trans hn)
    simpa only [S,H,eval_sub,preHilbertPoly_eq_choose_sub_add _ _ h1, show n-1+r=n+r-1 by omega,
      sub_nonneg, le_sub_iff_add_le', add_comm, add_zero, zero_add] using hN
  have coeff : 0 ≤ S.coeff r := by
    rcases lt_or_eq_of_le bound with h|h
    · rw [coeff_eq_zero_of_natDegree_lt h]
    · rwa [← h,coeff_natDegree]
  simp only [S,H,coeff_sub, coeff_preHilbertPoly_self,← pdeg,coeff_natDegree] at coeff
  rw [pdeg, ← qdeg, coeff_natDegree, qdeg] at coeff
  have fac : (0:ℚ) < r.factorial := by positivity
  have hmul := mul_nonneg fac.le coeff
  have unit : (r.factorial:ℚ)*(r.factorial:ℚ)⁻¹=1 := mul_inv_cancel₀ fac.ne'
  linarith only [hmul,unit]

private theorem polynomial_forward (P Q : Polynomial ℚ)
    (h : ∃ N : ℕ, ∀ n ≥ N, P.eval ((n:ℚ)+1)-P.eval (n:ℚ) = Q.eval ((n:ℚ)+1)) :
    Δ_[1] P.eval = fun x ↦ Q.eval (x+1) := by
  obtain ⟨N,hN⟩ := h
  have eq : P.comp (X+1)-P = Q.comp (X+1) := by
    apply eq_of_infinite_eval_eq
    apply ((Set.Ioi_infinite N).image (Nat.cast_injective (R:=ℚ)).injOn).mono
    rintro _ ⟨n,hn,rfl⟩
    simpa using hN n (Set.mem_Ioi.mp hn).le
  funext x
  simpa [fwdDiff] using congrArg (eval x) eq

private theorem weighted_derivative (P : Polynomial ℚ) (x : ℚ) :
    (Δ_[1]^[P.natDegree] P.eval) x = P.leadingCoeff*(P.natDegree.factorial:ℚ) := by
  rw [P.fwdDiff_iter_degree_eq_factorial]
  rfl

/-- If one eventually polynomial sequence is the running sum of another, its Hilbert
polynomial has one higher degree and the same factorial-weighted leading coefficient. -/
theorem accumulated_polynomial (P Q : Polynomial ℚ) (a b : ℕ → ℕ) (qne : Q ≠ 0)
    (ap : ∃ N : ℕ, ∀ n ≥ N, P.eval (n:ℚ) = a n)
    (bq : ∃ N : ℕ, ∀ n ≥ N, Q.eval (n:ℚ) = b n)
    (sum : ∀ n, a n = ∑ i ∈ Finset.range (n+1), b i) :
    P.natDegree = Q.natDegree+1 ∧
    (P.natDegree.factorial:ℚ)*P.leadingCoeff = (Q.natDegree.factorial:ℚ)*Q.leadingCoeff := by
  obtain ⟨A,ha⟩ := ap
  obtain ⟨B,hb⟩ := bq
  have step := polynomial_forward P Q ⟨max A B,by
    intro n hn
    have hA : A ≤ n := (le_max_left ..).trans hn
    have hB : B ≤ n := (le_max_right ..).trans hn
    rw [← Nat.cast_succ, ha _ (by omega), ha _ hA, hb _ (by omega), sum (n+1), sum n, Finset.sum_range_succ, Nat.cast_add]
    abel⟩
  have iter (j : ℕ) : (Δ_[1]^[j+1] P.eval) 0 = (Δ_[1]^[j] Q.eval) 1 := by
    rw [Function.iterate_succ_apply, step]
    simpa only [zero_add] using fwdDiff_iter_comp_add (1:ℚ) Q.eval 1 j 0
  have qlead : Q.leadingCoeff*(Q.natDegree.factorial:ℚ) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr qne) (by positivity)
  have more : Q.natDegree < P.natDegree := by
    by_contra! hn
    have eq := iter Q.natDegree
    rw [P.fwdDiff_iter_eq_zero_of_degree_lt (by omega), weighted_derivative] at eq
    exact qlead eq.symm
  have eqdeg : P.natDegree = Q.natDegree+1 := by
    by_contra hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show P.natDegree ≠ 0 by omega)
    have eq := iter j
    change P.natDegree = j+1 at hj
    rw [← hj, weighted_derivative, Q.fwdDiff_iter_eq_zero_of_degree_lt (by omega)] at eq
    have pne : P ≠ 0 := by
      rintro rfl
      simp at more
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr pne) (by positivity)) eq
  refine ⟨eqdeg,?_⟩
  have eq := iter Q.natDegree
  rw [← eqdeg,weighted_derivative,weighted_derivative] at eq
  linarith only [eq]

/-- Integer values on a tail force the normalized leading coefficient to be integral. -/
theorem factorial_leadingCoeff_integral (P : Polynomial ℚ)
    (tail : ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℤ, P.eval (n:ℚ) = z) :
    ∃ z : ℤ, (P.natDegree.factorial:ℚ)*P.leadingCoeff = z := by
  obtain ⟨N,hN⟩ := tail
  choose f hf using fun i : ℕ ↦ hN (N+i) (Nat.le_add_right ..)
  let d := P.natDegree
  refine ⟨∑ i ∈ Finset.range (d+1), ((-1:ℤ)^(d-i)*d.choose i)*f i, ?_⟩
  have eq := fwdDiff_iter_eq_sum_shift (1:ℚ) P.eval d (N:ℚ)
  rw [show (Δ_[1]^[d] P.eval) (N:ℚ) = P.leadingCoeff*(d.factorial:ℚ) from weighted_derivative P N] at eq
  rw [mul_comm,eq]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [nsmul_eq_mul, mul_one, zsmul_eq_mul, ← Nat.cast_add, hf i]
  push_cast
  rfl

end Nikodym
