import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset

namespace HypergraphJoints

/-- The colors are simple separately, so edges of different colors may coincide. The
dimension of the flat represented by an edge of color `i` is `dim i`. -/
structure Pattern (d r : ℕ) where
  dim : Fin r → ℕ
  dim_pos : ∀ i, 0 < dim i
  dim_lt : ∀ i, dim i < d
  edges : Fin r → Finset (Finset (Fin d))
  nonempty : ∀ i, (edges i).Nonempty
  uniform : ∀ i e, e ∈ edges i → e.card + dim i = d

namespace Pattern

variable {d r : ℕ} (H : Pattern d r)

abbrev Class (i : Fin r) := ↥(H.edges i)
abbrev Edge := (i : Fin r) × H.Class i
abbrev vertices (e : H.Edge) : Finset (Fin d) := e.2.val

def total (w : H.Edge → ℝ) : ℝ := ∑ e, w e
def subtotal (w : H.Edge → ℝ) (i : Fin r) : ℝ := ∑ e : H.Class i, w ⟨i, e⟩
def load (w : H.Edge → ℝ) (j : Fin d) : ℝ := ∑ e, if j ∈ H.vertices e then w e else 0

/-- Definition 1.7. -/
structure Covers (w : H.Edge → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  cover : ∀ j, 1 ≤ H.load w j

theorem sum_subtotal (w : H.Edge → ℝ) : ∑ i, H.subtotal w i = H.total w := by
  simp [total, subtotal, Fintype.sum_sigma]

theorem subtotal_nonneg {w : H.Edge → ℝ} (hw : H.Covers w) (i : Fin r) :
    0 ≤ H.subtotal w i := Finset.sum_nonneg fun _ _ => hw.nonneg _

theorem sum_load (w : H.Edge → ℝ) :
    ∑ j, H.load w j = ∑ e, ((H.vertices e).card : ℝ) * w e := by
  classical
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter]
  simp

theorem load_sum_ge {w : H.Edge → ℝ} (hw : H.Covers w) :
    (d : ℝ) ≤ ∑ e, ((H.vertices e).card : ℝ) * w e := by
  rw [← H.sum_load]
  simpa using (Finset.sum_le_sum (s := (univ : Finset (Fin d))) (fun j _ => hw.cover j))

theorem exact_load_sum {w : H.Edge → ℝ} (he : ∀ j, H.load w j = 1) :
    ∑ i, H.subtotal w i * (d - H.dim i : ℕ) = (d : ℝ) := by
  calc
    _ = ∑ e : H.Edge, ((H.vertices e).card : ℝ) * w e := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      rw [subtotal, Finset.sum_mul]
      apply sum_congr rfl
      intro e _
      have hc := H.uniform i e.val e.property
      have he' : (H.vertices ⟨i, e⟩).card = d - H.dim i := by
        change e.val.card = d - H.dim i
        omega
      rw [he', mul_comm]
    _ = _ := by rw [← H.sum_load]; simp [he]

/-- Proper edges force the positive denominator in Theorems 1.12 and 3.1. -/
theorem one_lt_total {w : H.Edge → ℝ} (hw : H.Covers w) (hd : 0 < d) :
    1 < H.total w := by
  have h := H.load_sum_ge hw
  have upper : ∑ e, ((H.vertices e).card : ℝ) * w e ≤ ((d : ℝ) - 1) * H.total w := by
    rw [total, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hu := H.uniform e.1 e.2.val e.2.property
    have hp := H.dim_pos e.1
    have hlt : (H.vertices e).card < d := by change e.2.val.card < d; omega
    apply mul_le_mul_of_nonneg_right _ (hw.nonneg e)
    have hc : ((H.vertices e).card : ℝ) + 1 ≤ d := by exact_mod_cast hlt
    linarith
  by_contra! small
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr hd')
  linarith

/-- The factorial and color factors in Theorem 1.12. Real powers implement the
paper's convention for edges of weight zero, including in colors of subtotal zero. -/
noncomputable def jointConstant (w : H.Edge → ℝ) : ℝ :=
  (d.factorial : ℝ) ^ (H.total w - 1) *
    (∏ i, ((H.dim i).factorial : ℝ) ^ (-H.subtotal w i)) *
    ∏ e, (w e / H.subtotal w e.1) ^ w e

end Pattern
end HypergraphJoints
