import Nikodym.StandardMonomials
import Nikodym.MonomialCounting
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! The normalized affine Hilbert function is antitone (Lemma 2.9). -/

open scoped Classical
namespace Nikodym

variable {E : Type*} [Field E] {d : ℕ}

/-- A degree-D homogenization of a standard exponent a has padding exponent
D−deg a. The weighted incidence count gives the paper's adjacent-degree bound. -/
theorem hilbert_growth_step (I : Ideal (GridPolynomial E d)) (D : ℕ) :
    (D+1)*hilbertFunctionNat I (D+1) ≤ (D+d+1)*hilbertFunctionNat I D := by
  let S := {a : Fin d →₀ ℕ | IsStandard I a}
  have down : IsLowerSet S := fun _ _ h hb => standard_of_le h hb
  have eq (n : ℕ) : (throughDegree S n).card = hilbertFunctionNat I n := by
    letI := (standardThrough_finite I n).fintype
    rw [hilbertFunctionNat_eq_standard, Set.ncard_eq_toFinset_card']
    congr 1
  simpa only [eq] using weighted_monomial_growth S down D

/-- Lemma 2.9 for the coordinate ring of any affine variety, including
reducible varieties and arbitrary defining ideals. -/
theorem hilbert_growth (I : Ideal (GridPolynomial E d)) {D₁ D₂ : ℕ} (h : D₂ ≤ D₁) :
    (hilbertFunctionNat I D₁ : ℝ) / (D₁+d).choose d ≤
      (hilbertFunctionNat I D₂ : ℝ) / (D₂+d).choose d := by
  apply (antitone_nat_of_succ_le (f := fun D : ℕ =>
    (hilbertFunctionNat I D : ℝ)/(D+d).choose d) ?_) h
  intro D
  have hb := hilbert_growth_step I D
  have hc := Nat.choose_mul_succ_eq (D+d) d
  have simpl : D+d+1-d = D+1 := by omega
  rw [simpl, show D+d+1 = (D+1)+d by omega] at hc
  have pos (j : ℕ) : (0:ℝ) < (j+d).choose d := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left d j)
  apply (div_le_div_iff₀ (pos (D+1)) (pos D)).mpr
  exact_mod_cast (show hilbertFunctionNat I (D+1) * (D+d).choose d ≤
    hilbertFunctionNat I D * (D+1+d).choose d from by
    apply Nat.le_of_mul_le_mul_right (c := D+1) _ (Nat.succ_pos D)
    calc
      _ = ((D+1)*hilbertFunctionNat I (D+1)) * (D+d).choose d := by ring
      _ ≤ ((D+d+1)*hilbertFunctionNat I D) * (D+d).choose d := Nat.mul_le_mul_right _ hb
      _ = hilbertFunctionNat I D * ((D+d).choose d*(D+1+d)) := by ring
      _ = _ := by rw [hc]; ring)

/-- The paper's statement in terms of its integer-valued Hilbert function. -/
theorem normalized_hilbert_antitone (I : Ideal (GridPolynomial E d)) {D₁ D₂ : ℕ} (h : D₂ ≤ D₁) :
    (hilbertFunction I D₁ : ℝ) / (D₁+d).choose d ≤
      (hilbertFunction I D₂ : ℝ) / (D₂+d).choose d := by
  simpa [hilbertFunction] using hilbert_growth I h

end Nikodym
