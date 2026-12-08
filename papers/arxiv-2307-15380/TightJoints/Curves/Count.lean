import TightJoints.Curves.Tests

namespace TightJoints.Curves.Configuration
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Nonempty P] {d : ℕ}
    (C : Configuration K P L d)

/-- The chosen jet conditions span the dual of the full space of
polynomials of degree at most n. This is the dimension count of Corollary 5.3. -/
theorem corollary5_3 (n : ℕ) (z : P → ℝ) (positive : ∀ p,0<z p) :
    (n+d).choose d ≤ ∑ p, (C.tests n z p).card := by
  classical
  let S := boundedExponents d n
  let V := restrictSupport K (S : Set (Exponent d))
  let values : V →ₗ[K] (p : P) → ↥(C.tests n z p) → K :=
    LinearMap.pi fun p => LinearMap.pi fun a => (C.derivative p a.val).comp V.subtype
  have inj : Function.Injective values := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f zero
    apply Subtype.ext
    apply C.zero_of_tests positive
    · apply Finset.sup_le
      intro a ha
      have sub : (f.val.support : Set (Exponent d)) ⊆ (S : Set (Exponent d)) := f.property
      exact mem_boundedExponents.mp (sub ha)
    · intro p a ha
      exact congrFun (congrFun zero p) ⟨a,ha⟩
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim : Module.finrank K V = S.card := by
    have dim' := Module.finrank_eq_card_basis (basisRestrictSupport K (S : Set (Exponent d)))
    exact dim'.trans ((Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe _))
  rw [dim,Module.finrank_pi_fintype] at bound
  simpa only [S,card_boundedExponents,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using bound

end
end TightJoints.Curves.Configuration
