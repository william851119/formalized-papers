import Kakeya.IndexCounts
import Kakeya.HasseFormula
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial Module Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] {k n : ℕ}

/-- The degree-n polynomial space in affine coordinates on a k-flat. -/
abbrev Space (K : Type*) [Field K] (k n : ℕ) :=
  ↥(restrictSupport K (boundedExponents k n : Set (Exponent k)))

theorem dimension : finrank K (Space K k n)=(n+k).choose k := by
  have h := Module.finrank_eq_card_basis (basisRestrictSupport K (boundedExponents k n : Set (Exponent k)))
  exact h.trans ((Fintype.card_coe _).trans (card_boundedExponents k n))

/-- The space of polynomials remaining after the order conditions `v` at the
points of the flat, in the notation T(v,n) of the flat-joints proof. -/
def residual (x : P→Fin k→K) (v : P→ℕ) (n : ℕ) : Submodule K (Space K k n) where
  carrier := {f | ∀ p, Vanishes (v p) (x p) f.val}
  zero_mem' := by simp [Vanishes]
  add_mem' := by
    intro f g hf hg p a ha
    simp only [Submodule.coe_add,map_add,hf p a ha,hg p a ha,add_zero]
  smul_mem' := by
    intro c f hf p a ha
    change eval (x p) (hasse a (c • f.val))=0
    rw [map_smul,smul_eq_C_mul,map_mul,hf p a ha,mul_zero]

theorem antitone (x : P→Fin k→K) (n : ℕ) : Antitone (fun v : P→ℕ => residual x v n) := by
  intro v w le f hf p a ha
  exact hf p a (ha.trans_le (le p))

theorem degree (f : Space K k n) : f.val.totalDegree≤n := by
  apply Finset.sup_le
  intro a ha
  exact mem_boundedExponents.mp (f.property ha)

/-- Vanishing at a single point past the degree exhausts the polynomial
space regardless of conditions at the other points. -/
theorem exhausted (x : P→Fin k→K) (v : P→ℕ) {p : P} (h : n<v p) : residual x v n=⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  apply (Submodule.mem_bot K).mpr
  apply Subtype.ext
  apply (shift (x p)).injective
  change shift (x p) f.val=shift (x p) 0
  rw [map_zero]
  ext a
  rcases lt_or_ge a.degree (v p) with small|big
  · simpa only [coeff_zero,←eval_hasse] using hf p a small
  · rw [←eval_hasse,hasse_eq_zero_of_totalDegree_lt _ _ ((degree f).trans_lt (h.trans_le big)),map_zero,coeff_zero]

variable [DecidableEq P]
def advance (v : P→ℕ) (p : P) := Function.update v p (v p+1)

theorem advance_ge (v : P→ℕ) (p : P) : v≤advance v p := by
  intro q
  by_cases eq : q=p <;> simp [advance,eq]

/-- Each step consumes the rank of the new point conditions on the current
polynomial space. This definition does not assume generic position. -/
def increment (x : P→Fin k→K) (n : ℕ) (v : P→ℕ) (p : P) :=
  finrank K (residual x v n) - finrank K (residual x (advance v p) n)

theorem advance_space (x : P→Fin k→K) (n : ℕ) (v : P→ℕ) (p : P) :
    residual x (advance v p) n = residual x v n ⊓ residual x (Pi.single p (v p+1)) n := by
  ext f
  refine ⟨fun h => ⟨antitone x n (advance_ge v p) h,?_⟩,?_⟩
  · intro q a ha
    by_cases eq : q=p
    · subst q
      exact h p a (by simpa [advance] using ha)
    · simp [Pi.single_eq_of_ne eq] at ha
  · rintro ⟨h,hs⟩ q a ha
    by_cases eq : q=p
    · subst q
      exact hs p a (by simpa [advance] using ha)
    · exact h q a (by simpa [advance,eq] using ha)

/-- Raising prior orders at other points can only decrease this point's
rank increment (Tidor–Yu–Zhao, Lemma 3.2). -/
theorem increment_antitone (x : P→Fin k→K) (n : ℕ) {v w : P→ℕ} (le : v≤w) {p : P}
    (same : v p=w p) : increment x n w p ≤ increment x n v p := by
  letI : Module.Finite K (Space K k n) := Module.Finite.of_basis
    (basisRestrictSupport K (boundedExponents k n : Set (Exponent k)))
  let U := residual x v n
  let W := residual x w n
  let S := residual x (Pi.single p (v p+1)) n
  have inc : W≤U := antitone x n le
  have join := Submodule.finrank_mono (sup_le_sup_right inc S)
  have a := Submodule.finrank_sup_add_finrank_inf_eq U S
  have b := Submodule.finrank_sup_add_finrank_inf_eq W S
  rw [increment,increment,advance_space,advance_space,←same]
  change finrank K W-finrank K ↥(W⊓S)≤finrank K U-finrank K ↥(U⊓S)
  omega

end
end KKEntropy.Questions.FlatCounts.Jets
