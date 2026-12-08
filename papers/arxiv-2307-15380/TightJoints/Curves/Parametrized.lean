import TightJoints.Curves.Basic
import Mathlib.RingTheory.Polynomial.Basic

namespace TightJoints.Curves
open MvPolynomial Module Finset
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

/-- A polynomial parametrization whose truncated coordinate ring is exactly
the indicated space of univariate polynomials has that Hilbert degree. -/
def parametrized (g : Fin d → Polynomial K) (D : ℕ) (positive : 0<D)
    (coordinates : ∀ i, (g i).natDegree ≤ D) (free : ∃ i, g i = Polynomial.X)
    (powers : ∀ n m, m ≤ D*n → ∃ f : Ambient d K, f.totalDegree ≤ n ∧ aeval g f = Polynomial.X^m) :
    Curve d K := by
  classical
  let φ : Ambient d K →ₐ[K] Polynomial K := aeval g
  let I := RingHom.ker φ
  have surj : Function.Surjective φ := by
    obtain ⟨i,hi⟩ := free
    let ψ : Polynomial K →ₐ[K] Ambient d K := Polynomial.aeval (X i : Ambient d K)
    have id : φ.comp ψ = AlgHom.id K _ := by ext; simp [φ, ψ, hi]
    exact fun f => ⟨ψ f,DFunLike.congr_fun id f⟩
  let E := Ideal.quotientKerAlgEquivOfSurjective surj
  refine ⟨I, RingHom.ker_isPrime _, D, positive, 1, 0, ?_⟩
  intro n _
  have eq : (filteredRing I n).map E.toLinearEquiv.toLinearMap = Polynomial.degreeLT K (D*n+1) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
      change φ f ∈ Polynomial.degreeLT K _
      have bd := aeval_natDegree_le f ((mem_restrictTotalDegree ..).mp hf) g coordinates
      apply Polynomial.mem_degreeLT.mpr
      apply Polynomial.degree_le_natDegree.trans_lt
      exact_mod_cast (show (φ f).natDegree < D*n+1 by rw [Nat.mul_comm]; exact Nat.lt_succ_of_le bd)
    · rw [Polynomial.degreeLT_eq_span_X_pow]
      apply Submodule.span_le.mpr
      intro u hu
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
      obtain ⟨f,hf,rep⟩ := powers n m (by simpa [Nat.lt_succ_iff] using hm)
      exact ⟨Ideal.Quotient.mk I f, ⟨f, (mem_restrictTotalDegree ..).mpr hf,rfl⟩, rep⟩
  have dim := (Polynomial.degreeLTEquiv K (D*n+1)).finrank_eq
  rw [← eq, LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
  exact_mod_cast dim

end
end TightJoints.Curves
