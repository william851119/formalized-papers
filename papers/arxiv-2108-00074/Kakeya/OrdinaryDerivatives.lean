import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic

/-! Ordinary derivatives in the sentence preceding Definition 4. -/

namespace Kakeya
open MvPolynomial
noncomputable section

def mixedPartial {F σ : Type*} [CommSemiring F] (vars : List σ) (f : MvPolynomial σ F) :
    MvPolynomial σ F := vars.foldr (fun i g ↦ pderiv i g) f

/-- The literal assertion about all ordinary derivatives, specialized to the
three-variable polynomial ring over the two-element field. -/
def printedOrdinaryClaim : Prop :=
  ∀ (vars : List (Fin 3)), 2 < vars.length → ∀ f : MvPolynomial (Fin 3) (ZMod 2), mixedPartial vars f = 0

theorem mixed_partial_example :
    mixedPartial [0,1,2] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 2)) = 1 := by
  simp [mixedPartial,Derivation.leibniz,pderiv_X,smul_eq_mul]

theorem refute_printedOrdinaryClaim : ¬printedOrdinaryClaim := by
  intro h
  have H := h [0,1,2] (by decide) (X 0 * X 1 * X 2)
  rw [mixed_partial_example] at H
  exact one_ne_zero H

private theorem iterate_pderiv_monomial {F σ : Type*} [CommSemiring F] (i : σ) (m : σ →₀ ℕ)
    (a : F) (k : ℕ) :
    (pderiv i)^[k] (monomial m a) = monomial (m-Finsupp.single i k) (a*((m i).descFactorial k : ℕ)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pderiv_monomial,Nat.descFactorial_succ,Nat.cast_mul,
      tsub_tsub,← Finsupp.single_add,Finsupp.tsub_apply,Finsupp.single_eq_same]
    ring_nf

/-- Repeated ordinary differentiation in one fixed variable is zero from the
characteristic onward. -/
theorem repeated_partial_eq_zero {F σ : Type*} [Field F] (p : ℕ) [CharP F p]
    (hp : 0 < p) (i : σ) (k : ℕ) (hk : p≤k) (f : MvPolynomial σ F) : (pderiv i)^[k] f = 0 := by
  let D : Module.End F (MvPolynomial σ F) := (pderiv i).toLinearMap
  change (D : _ → _)^[k] f = 0
  rw [← Module.End.pow_apply]
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [map_add,hf,hg]
  | monomial m a =>
    rw [Module.End.pow_apply]
    change (pderiv i)^[k] (monomial m a) = 0
    rw [iterate_pderiv_monomial]
    have van : (((m i).descFactorial k : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F p _).mpr ((Nat.dvd_factorial hp hk).trans (Nat.factorial_dvd_descFactorial _ _))
    simp [van]

end
end Kakeya
