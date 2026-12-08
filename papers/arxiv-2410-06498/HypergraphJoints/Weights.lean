import HypergraphJoints.Basic
import CliquePowers.EntropyFinite
import Mathlib.Algebra.BigOperators.Field

namespace HypergraphJoints.Pattern
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (H : Pattern d r) {w : H.Edge → ℝ} (hw : H.Covers w)
include hw

theorem weight_le_subtotal (e : H.Edge) : w e ≤ H.subtotal w e.1 :=
  single_le_sum (fun f _ => hw.nonneg ⟨e.1,f⟩) (mem_univ e.2)

/-- Edge sampling within a color. A zero subtotal contributes zero to all entropy
expressions. We choose the uniform distribution on that color in this case. -/
def edgeLaw (i : Fin r) : Law (H.Class i) :=
  if hi : 0 < H.subtotal w i then
    ⟨fun e => w ⟨i,e⟩ / H.subtotal w i,
      fun e => div_nonneg (hw.nonneg _) hi.le, by
        rw [← sum_div]
        exact div_self hi.ne'⟩
  else
    CliquePowers.Entropy.uniform univ
      ⟨⟨(H.nonempty i).choose, (H.nonempty i).choose_spec⟩, mem_univ _⟩

theorem subtotal_mass (i : Fin r) (e : H.Class i) :
    H.subtotal w i * (H.edgeLaw hw i).mass e = w ⟨i,e⟩ := by
  by_cases hi : 0 < H.subtotal w i
  · simp only [edgeLaw, dif_pos hi]; field_simp
  · have z := le_antisymm (le_of_not_gt hi) (H.subtotal_nonneg hw i)
    have ez : w ⟨i,e⟩ = 0 := le_antisymm ((H.weight_le_subtotal hw ⟨i,e⟩).trans_eq z) (hw.nonneg _)
    rw [z,zero_mul,ez]

theorem subtotal_entropy (i : Fin r) :
    H.subtotal w i * nats (H.edgeLaw hw i) =
      -∑ e : H.Class i, w ⟨i,e⟩ * log (w ⟨i,e⟩ / H.subtotal w i) := by
  rw [nats, mul_sum, ←sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  rw [term, mul_neg, ←mul_assoc, subtotal_mass]
  by_cases h : 0 < H.subtotal w i
  · simp only [edgeLaw, dif_pos h]
  · have z := le_antisymm (le_of_not_gt h) (H.subtotal_nonneg hw i)
    have ez : w ⟨i,e⟩ = 0 := le_antisymm ((H.weight_le_subtotal hw ⟨i,e⟩).trans_eq z) (hw.nonneg _)
    simp [ez]

private theorem colorFactor_pos (e : H.Edge) : 0 < (w e / H.subtotal w e.1) ^ w e := by
  rcases (hw.nonneg e).eq_or_lt with eq|wp
  · simp [←eq]
  · exact rpow_pos_of_pos (div_pos wp (wp.trans_le (H.weight_le_subtotal hw e))) _

theorem constant_pos : 0 < H.jointConstant w := by
  unfold jointConstant
  apply mul_pos
  · apply mul_pos (rpow_pos_of_pos (by positivity) _)
    exact prod_pos (fun _ _ => rpow_pos_of_pos (by positivity) _)
  · exact prod_pos (fun e _ => H.colorFactor_pos hw e)

theorem log_constant :
    log (H.jointConstant w) = (H.total w - 1) * log (d.factorial : ℝ) -
      (∑ i, H.subtotal w i * log ((H.dim i).factorial : ℝ)) -
      ∑ i, H.subtotal w i * nats (H.edgeLaw hw i) := by
  have fac (i : Fin r) : 0 < ((H.dim i).factorial : ℝ) := by positivity
  have plane : 0 < ∏ i, ((H.dim i).factorial : ℝ) ^ (-H.subtotal w i) :=
    prod_pos fun i _ => rpow_pos_of_pos (fac i) _
  have edges : 0 < ∏ e, (w e / H.subtotal w e.1) ^ w e :=
    prod_pos fun e _ => H.colorFactor_pos hw e
  have ambient : 0 < (d.factorial : ℝ) := by positivity
  rw [jointConstant, log_mul (mul_pos (rpow_pos_of_pos ambient _) plane).ne' edges.ne',
    log_mul (rpow_pos_of_pos ambient _).ne' plane.ne', log_rpow ambient,
    log_prod (fun i _ => (rpow_pos_of_pos (fac i) _).ne'),
    log_prod (fun e _ => (H.colorFactor_pos hw e).ne')]
  simp_rw [log_rpow (fac _), neg_mul, sum_neg_distrib, H.subtotal_entropy hw]
  have terms (e : H.Edge) :
      log ((w e / H.subtotal w e.1) ^ w e) = w e * log (w e / H.subtotal w e.1) := by
    rcases (hw.nonneg e).eq_or_lt with z|wp
    · simp [←z]
    · exact log_rpow (div_pos wp (wp.trans_le (H.weight_le_subtotal hw e))) _
  simp_rw [terms]
  rw [Fintype.sum_sigma]
  simp only [sum_neg_distrib]
  ring

end
end HypergraphJoints.Pattern
