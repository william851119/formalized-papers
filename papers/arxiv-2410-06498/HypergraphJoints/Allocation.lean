import HypergraphJoints.Geometry
import HypergraphJoints.Weights

namespace HypergraphJoints.Pattern
open Finset Real
open scoped Classical
noncomputable section

variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r → Type*} (C : Configuration K H P L)

/-- The two conclusions in Theorem 3.1. Extending the allocation by zero off the
flat gives the same column sum as summing just over the incident points. -/
structure Allocates (w : H.Edge → ℝ) (W : P → ℝ) (b : P → (i : Fin r) → L i → ℝ) : Prop where
  nonneg : ∀ p i l, 0 ≤ b p i l
  off : ∀ p i l, C.point p ∉ C.flat i l → b p i l = 0
  joint : ∀ p T, H.Forms L C.flat (C.point p) T →
    W p ≤ (∏ e, (b p e.1 (T e)) ^ w e) ^ (1 / (H.total w - 1))
  flat : ∀ i l, ∑ p, b p i l ≤ ((H.dim i).factorial : ℝ)⁻¹

def KeyInequality (w : H.Edge → ℝ) : Prop :=
  ∀ W : P → ℝ, (∀ p, 0 ≤ W p) → (∑ p, W p) = (d.factorial : ℝ)⁻¹ →
    ∃ b, Allocates C w W b

namespace Allocates

variable {C} {w : H.Edge → ℝ} {W : P → ℝ} {b : P → (i : Fin r) → L i → ℝ}
    (A : Allocates C w W b) (hw : H.Covers w) (hd : 0 < d)
    {p : P} {T : H.Tuple L} (forms : H.Forms L C.flat (C.point p) T) (wp : 0 < W p)
include A hw hd forms wp

private theorem product_pos : 0 < ∏ e, b p e.1 (T e) ^ w e := by
  have nonneg : 0 ≤ ∏ e, b p e.1 (T e) ^ w e :=
    prod_nonneg fun e _ => rpow_nonneg (A.nonneg ..) _
  rcases nonneg.eq_or_lt with z|pos
  · have bound := A.joint p T forms
    rw [←z, zero_rpow (one_div_ne_zero (sub_pos.mpr (H.one_lt_total hw hd)).ne')] at bound
    exact (wp.not_ge bound).elim
  · exact pos

theorem positive (e : H.Edge) (weight : 0 < w e) : 0 < b p e.1 (T e) := by
  rcases (A.nonneg p e.1 (T e)).eq_or_lt with z|pos
  · have factor : b p e.1 (T e) ^ w e = 0 := by rw [←z, zero_rpow weight.ne']
    have vanishes := Finset.prod_eq_zero (s := (univ : Finset H.Edge)) (f := fun e => b p e.1 (T e) ^ w e) (mem_univ e) factor
    exact ((A.product_pos hw hd forms wp).ne' vanishes).elim
  · exact pos

theorem log_joint : (H.total w - 1) * log (W p) ≤ ∑ e, w e * log (b p e.1 (T e)) := by
  have den := sub_pos.mpr (H.one_lt_total hw hd)
  have logle := log_le_log wp (A.joint p T forms)
  rw [log_rpow (A.product_pos hw hd forms wp)] at logle
  have pos (e : H.Edge) : 0 < b p e.1 (T e) ^ w e := by
    rcases (hw.nonneg e).eq_or_lt with z|hw'
    · simp [←z]
    · exact rpow_pos_of_pos (A.positive hw hd forms wp e hw') _
  have logTerm (e : H.Edge) : log (b p e.1 (T e) ^ w e) = w e * log (b p e.1 (T e)) := by
    rcases (hw.nonneg e).eq_or_lt with z|hw'
    · simp [←z]
    · exact log_rpow (A.positive hw hd forms wp e hw') _
  rw [log_prod (fun e _ => (pos e).ne')] at logle
  simp_rw [logTerm] at logle
  rwa [one_div, ←div_eq_inv_mul, le_div_iff₀ den, mul_comm] at logle

end Allocates
end
end HypergraphJoints.Pattern
