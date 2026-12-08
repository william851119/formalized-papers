import GraphPolyNormal.Factors
import Mathlib.Algebra.Polynomial.RingDivision

namespace GraphPolyNormal
open Polynomial
noncomputable section

def unsignedRow (P : ℝ[X]) := C ((-1:ℝ)^P.natDegree)*P.comp (-X)

private theorem coeff_comp_neg (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k=(-1:ℝ)^k*P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp [add_comp,hf,hg,mul_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.mul_comp_neg_X,C_comp,pow_comp,X_comp,
      neg_eq_neg_one_mul,mul_pow]
    rw [show (-1:ℝ[X])^n=C ((-1:ℝ)^n) by simp]
    simp only [coeff_C_mul,coeff_X_pow]
    split_ifs with h <;> first | (subst k; ring) | ring

theorem unsignedRow_coeff (P : ℝ[X]) (k : ℕ) :
    (unsignedRow P).coeff k=(-1:ℝ)^(P.natDegree+k)*P.coeff k := by
  simp only [unsignedRow,coeff_C_mul,coeff_comp_neg,pow_add,mul_assoc]

theorem unsignedRow_coeff_of_le (P : ℝ[X]) {k : ℕ} (h : k≤P.natDegree) :
    (unsignedRow P).coeff k=(-1:ℝ)^(P.natDegree-k)*P.coeff k := by
  rw [unsignedRow_coeff,show P.natDegree+k=P.natDegree-k+2*k by omega,pow_add,pow_mul]
  norm_num

theorem unsignedRow_monic {P : ℝ[X]} (h : P.Monic) : (unsignedRow P).Monic := by
  simpa [unsignedRow] using h.neg_one_pow_natDegree_mul_comp_neg_X

@[simp] theorem unsignedRow_degree (P : ℝ[X]) : (unsignedRow P).natDegree=P.natDegree := by
  rw [unsignedRow,natDegree_C_mul (by positivity : (-1:ℝ)^P.natDegree≠0),natDegree]
  simp [natDegree]

theorem unsignedRow_splits {P : ℝ[X]} (h : P.Splits) : (unsignedRow P).Splits :=
  (Splits.C _).mul h.comp_neg_X

@[simp] theorem unsignedRow_multiplicity (P : ℝ[X]) : (unsignedRow P).rootMultiplicity 0=P.rootMultiplicity 0 := by
  rw [←count_roots,←count_roots,unsignedRow,roots_C_mul _ (pow_ne_zero _ (by norm_num)),roots_comp_neg_X]
  simpa only [neg_zero] using Multiset.count_map_eq_count' (fun x:ℝ=> -x) P.roots neg_injective (0:ℝ)

theorem unsignedRow_root {P : ℝ[X]} (x : ℝ) : (unsignedRow P).IsRoot x ↔ P.IsRoot (-x) := by
  simp [Polynomial.IsRoot,unsignedRow,eval_comp]

end
end GraphPolyNormal
