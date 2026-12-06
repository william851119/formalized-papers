import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two scope and sign corrections in the calculation following Lemma 4.4. -/

namespace Spread
open Set Finset
noncomputable section

def printedConcavity : Prop :=
  ∀ d : ℕ, 2≤d → ConcaveOn ℝ (Ici 0) (fun x : ℝ => x^((d:ℝ)/((d:ℝ)-1)))

theorem refute_printedConcavity : ¬ printedConcavity := by
  intro claim
  have h := claim 2 (by decide)
  have h' := h.2 (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) (show (2:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  norm_num [smul_eq_mul,Real.rpow_two] at h'

theorem incidence_power_convex (d : ℕ) (hd : 2≤d) :
    ConvexOn ℝ (Ici 0) (fun x : ℝ => x^((d:ℝ)/((d:ℝ)-1))) := by
  have dr : (2:ℝ)≤d := by exact_mod_cast hd
  exact convexOn_rpow ((one_le_div (by linarith)).mpr (by linarith))

def printedAuxiliaryInequality : Prop :=
  ∀ a b : ℝ, b≤a → 0≤b → 1+a-b ≤ (1-a)⁻¹*(1-b)

theorem refute_printedAuxiliaryInequality : ¬ printedAuxiliaryInequality := by
  intro claim
  have h := claim 2 0 (by norm_num) le_rfl
  norm_num at h

theorem auxiliary_inequality {a b : ℝ} (hba : b≤a) (hb : 0≤b) (ha : a<1) :
    1+a-b ≤ (1-a)⁻¹*(1-b) := by
  rw [←div_eq_inv_mul,le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (hb.trans hba) (sub_nonneg.mpr hba)]

/-- The extra hypothesis a<1 follows at every nonempty line family in the paper. -/
theorem incidence_fraction_lt_one {ι : Type*} (N : Finset ι) (m : ι → ℕ) {d q x : ℕ}
    (hd : 2≤d) (hq : 2≤q) (hx : 0<x) (room : N.card+x≤q^d)
    (mass : ∑ i ∈ N, m i=(q-1)*x) : 1/((d:ℝ)-1)*((x:ℝ)/(q:ℝ)^d) < 1 := by
  have ne : N.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at mass
    have := Nat.mul_pos (show 0<q-1 by omega) hx
    omega
  have xlt : (x:ℝ)<(q:ℝ)^d := by exact_mod_cast (show x<q^d by have := Finset.card_pos.mpr ne; omega)
  have dr : (2:ℝ)≤d := by exact_mod_cast hd
  have qr : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have pos := pow_pos qr d
  have ha : 1/((d:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_right ha (div_nonneg (Nat.cast_nonneg x) pos.le)
  rw [one_mul] at h
  exact h.trans_lt ((div_lt_one pos).mpr xlt)

end
end Spread
