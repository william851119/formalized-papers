import HypergraphJoints.Basic
import Mathlib.Algebra.BigOperators.Field

namespace HypergraphJoints.Pattern
open Finset Real
open scoped Classical
noncomputable section
variable {d r : ℕ} (H : Pattern d r) {w : H.Edge → ℝ} (hw : H.Covers w) (hd : 0 < d)

def mask : H.Edge ⊕ Fin d → Finset (Fin d)
  | .inl e => (H.vertices e)ᶜ
  | .inr j => {j}

def dualWeight : H.Edge ⊕ Fin d → ℝ
  | .inl e => w e / (H.total w - 1)
  | .inr j => (H.load w j - 1) / (H.total w - 1)

include hw hd in
theorem dual_nonneg (z : H.Edge ⊕ Fin d) : 0 ≤ H.dualWeight (w := w) z := by
  cases z with
  | inl e => exact div_nonneg (hw.nonneg e) (sub_nonneg.mpr (H.one_lt_total hw hd).le)
  | inr j => exact div_nonneg (sub_nonneg.mpr (hw.cover j)) (sub_nonneg.mpr (H.one_lt_total hw hd).le)

include hw hd in
theorem dual_exact (j : Fin d) :
    (∑ z, if j ∈ H.mask z then H.dualWeight (w := w) z else 0) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [mask, dualWeight, mem_compl, mem_singleton]
  have rest : (∑ e, if j ∉ H.vertices e then w e / (H.total w - 1) else 0) =
      (H.total w - H.load w j) / (H.total w - 1) := by
    rw [total, load, ←sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro e _
    by_cases hj : j ∈ H.vertices e <;> simp [hj]
  rw [rest]
  simp only [Finset.sum_ite_eq,mem_univ,if_true]
  field_simp [(sub_pos.mpr (H.one_lt_total hw hd)).ne']
  ring

theorem maskSize (e : H.Edge) : (H.mask (.inl e)).card = H.dim e.1 := by
  rw [mask, card_compl, Fintype.card_fin]
  have k := H.uniform e.1 e.2.val e.2.property
  change d - e.2.val.card = _
  omega

include hw hd in
theorem dual_dimension :
    (∑ e : H.Edge, (w e / (H.total w - 1)) * H.dim e.1) +
      ∑ j, (H.load w j - 1) / (H.total w - 1) = (d : ℝ) := by
  have doubleCount :
      (∑ z, H.dualWeight (w := w) z * (H.mask z).card) =
      ∑ j : Fin d, ∑ z, if j ∈ H.mask z then H.dualWeight (w := w) z else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [←sum_filter]
    simp [mul_comm]
  simp only [H.dual_exact hw hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at doubleCount
  rw [Fintype.sum_sum_type] at doubleCount
  simp only [H.maskSize] at doubleCount
  simpa only [dualWeight, mask, card_singleton, Nat.cast_one, mul_one] using doubleCount

end
end HypergraphJoints.Pattern
