import Kakeya.IndexCounts
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.Positivity

/-! Uniform binomial estimates for the index counts in §3. -/

namespace Kakeya
open Polynomial Filter Asymptotics
open scoped Topology
noncomputable section

/-- A polynomial of degree at most d differs from its degree-d term by O(k^(d−1)). -/
theorem remainder_bigO (P : Polynomial ℝ) (d : ℕ) (hd : P.natDegree ≤ d) :
    (fun k : ℕ => P.eval (k:ℝ) - P.coeff d*(k:ℝ)^d) =O[atTop] (fun k : ℕ => (k:ℝ)^(d-1)) := by
  let B := P-monomial d (P.coeff d)
  have deg : B.degree ≤ (X^(d-1) : Polynomial ℝ).degree := by
    rw [degree_X_pow]
    apply (degree_le_iff_coeff_zero _ _).mpr
    intro i hi
    have h : d-1 < i := by exact_mod_cast hi
    by_cases eqi : d=i
    · simp [B, eqi]
    · have hlt : P.natDegree < i := by omega
      simp [B, coeff_eq_zero_of_natDegree_lt hlt, coeff_monomial, eqi]
  have bound := (isBigO_atTop_of_degree_le B (X^(d-1)) deg).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [B,Function.comp_def,eval_monomial] using bound

/-- The polynomial equal to choose(ak+d−1,d) on k≥1. -/
def choosePoly (a d : ℕ) : Polynomial ℝ := (preHilbertPoly ℝ d 1).comp (C (a:ℝ)*X)

theorem choosePoly_eval (a d k : ℕ) (ha : 0<a) (hk : 0<k) :
    (choosePoly a d).eval (k:ℝ) = (a*k+d-1).choose d := by
  have h := Nat.mul_pos ha hk
  simp only [choosePoly, eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul,
    preHilbertPoly_eq_choose_sub_add _ _ h, show a*k-1+d = a*k+d-1 by omega]

theorem choosePoly_degree (a d : ℕ) (ha : 0<a) : (choosePoly a d).natDegree=d := by
  have h : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [choosePoly, natDegree_comp, natDegree_preHilbertPoly, natDegree_C_mul_X _ h,mul_one]

theorem choosePoly_lead (a d : ℕ) (ha : 0<a) :
    (choosePoly a d).leadingCoeff = (a:ℝ)^d/d.factorial := by
  have h : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [choosePoly, leadingCoeff_comp (by rw [natDegree_C_mul_X _ h]; decide), natDegree_preHilbertPoly,
    leadingCoeff_preHilbertPoly, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one, div_eq_mul_inv, mul_comm]

theorem choose_bigO (a d : ℕ) (ha : 0<a) :
    (fun k : ℕ => ((a*k+d-1).choose d : ℝ) - ((a:ℝ)^d/d.factorial)*(k:ℝ)^d) =O[atTop]
      (fun k : ℕ => (k:ℝ)^(d-1)) := by
  have hd := choosePoly_degree a d ha
  have hb := remainder_bigO (choosePoly a d) d hd.le
  have coeff : (choosePoly a d).coeff d = (a:ℝ)^d/d.factorial := by
    calc
      _ = (choosePoly a d).coeff (choosePoly a d).natDegree := congrArg (choosePoly a d).coeff hd.symm
      _ = _ := (coeff_natDegree).trans (choosePoly_lead a d ha)
  apply hb.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [choosePoly_eval _ _ _ ha hk, coeff]

end
end Kakeya
