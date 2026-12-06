import Nikodym.SparsePolynomial
import Nikodym.TangentFamily
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Heights of geometric points in affine domains and dimensions of hypersurface fibers. -/
namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E]

private theorem polynomial_point_height (s : ℕ) (x : Fin s → E) :
    (RingHom.ker (eval x)).height = s := by
  induction s with
  | zero =>
    have H : RingHom.ker (eval x) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp (by
      intro f g eq
      obtain ⟨a,rfl⟩ := C_surjective (Fin 0) f
      obtain ⟨b,rfl⟩ := C_surjective (Fin 0) g
      simpa using congrArg (C (σ := Fin 0)) eq)
    simp [H]
  | succ n ih =>
    let y := Fin.tail x
    let φ : Polynomial (GridPolynomial E n) →+* E := familyEval (x 0) y
    let M := RingHom.ker φ
    have surj : Function.Surjective φ := fun a => ⟨Polynomial.C (C a), by simp [φ, familyEval]⟩
    haveI : M.IsMaximal := RingHom.ker_isMaximal_of_surjective φ surj
    let e := (finSuccEquiv E n).toRingEquiv
    have ident : RingHom.ker (eval x) = M.comap e := by
      ext f
      change eval x f = 0 ↔ familyEval (x 0) y (finSuccEquiv E n f) = 0
      rw [← Fin.cons_self_tail x, eval_eq_eval_mv_eval']
      rfl
    have hu : M.under (GridPolynomial E n) = RingHom.ker (eval y) := by
      ext f
      change familyEval (x 0) y (Polynomial.C f) = 0 ↔ eval y f = 0
      simp [familyEval]
    rw [ident, e.height_comap, Polynomial.height_eq_height_add_one (M.under (GridPolynomial E n)) M,
      hu, ih]
    simp

theorem affine_point_height_ge {A : Type*} [CommRing A] [IsDomain A] [Algebra E A]
    [Algebra.FiniteType E A] (z : A →ₐ[E] E) {k : ℕ}
    (dim : (k : Cardinal) ≤ Algebra.trdeg E A) :
    (k : ℕ∞) ≤ (RingHom.ker z.toRingHom).height := by
  obtain ⟨s,g,inj,int⟩ := exists_integral_inj_algHom_of_fg E A
  let P := GridPolynomial E s
  letI : Algebra P A := g.toRingHom.toAlgebra
  haveI : IsScalarTower E P A := .of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : Algebra.IsIntegral P A := ⟨int⟩
  haveI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr inj
  have tb := (IsTranscendenceBasis.mvPolynomial (Fin s) E).algebraMap_comp (A := A)
  have ks : k ≤ s := by
    have h := (Cardinal.lift_le.mpr dim).trans_eq tb.lift_cardinalMk_eq_trdeg.symm
    simpa using h
  let M := RingHom.ker z.toRingHom
  have surj : Function.Surjective z := fun a => ⟨algebraMap E A a, by simp⟩
  haveI : M.IsMaximal := RingHom.ker_isMaximal_of_surjective _ surj
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E A
  haveI : IsIntegrallyClosed P := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin s) E))
  let x := fun i : Fin s => z (g (X i))
  have hz : M.under P = RingHom.ker (eval x) := by
    have h : z.comp g = aeval x := by ext i; simp [x]
    ext f
    change z (g f) = 0 ↔ eval x f = 0
    exact (congrArg (fun v => v = 0) (AlgHom.congr_fun h f)).to_iff
  have hs : (M.under P).height ≤ M.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (M.under P) M]
    exact le_self_add
  rw [hz, polynomial_point_height] at hs
  exact (by exact_mod_cast ks : (k : ℕ∞) ≤ s).trans hs

end
end Nikodym
