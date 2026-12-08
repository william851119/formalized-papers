import TightJoints.Varieties.Infinitesimal
import TightJoints.Curves.LeadingMonomial
import Mathlib.LinearAlgebra.Quotient.Basic

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

theorem origin_shift (f : Ambient k K) : Kakeya.shift (0 : Point k K) f = f := by
  have eq : (Kakeya.shift (0 : Point k K)).toAlgHom = AlgHom.id K (Ambient k K) := by
    ext j; simp [Kakeya.shift]
  exact AlgHom.congr_fun eq f

theorem low_coeff_zero {a : Fin k →₀ ℕ} {r : ℕ} (lt : a.degree<r) {f : Ambient k K}
    (hf : f∈(originIdeal k K)^r) : coeff a f=0 := by
  have h := ((Kakeya.vanishes_iff_mem r (0 : Point k K) f).mpr hf) a lt
  rwa [Kakeya.eval_hasse,origin_shift] at h

/-- Extraction of a Taylor coefficient from the truncated parameter ring. -/
def jetCoeff (K : Type*) [Field K] (a : Fin k →₀ ℕ) {r : ℕ} (lt : a.degree<r) :
    JetRing k K r →ₗ[K] K :=
  (((originIdeal k K)^r).restrictScalars K).liftQ (lcoeff K a) (fun _ hf => low_coeff_zero lt hf)

@[simp] theorem jetCoeff_mk (a : Fin k →₀ ℕ) {r : ℕ} (lt : a.degree<r) (f : Ambient k K) :
    jetCoeff K a lt (jetQuot k K r f)=coeff a f := rfl

/-- Substituting polynomials with fixed linear parts preserves the leading
homogeneous term of every polynomial of prescribed vanishing order. -/
theorem leading_substitution (x y : Fin d → Ambient k K)
    (hx : ∀i,x i∈originIdeal k K) (hy : ∀i,y i∈originIdeal k K)
    (error : ∀i,x i-y i∈(originIdeal k K)^2) (f : Ambient d K) {s : ℕ}
    (hf : f∈(originIdeal d K)^s) :
    aeval x f - aeval y f ∈ (originIdeal k K)^(s+1) := by
  classical
  conv => enter [2]; rw [f.as_sum,map_sum,map_sum,←sum_sub_distrib]
  apply Ideal.sum_mem
  intro b hb
  have high : s≤b.degree := by
    by_contra! lt
    exact (mem_support_iff.mp hb) (low_coeff_zero lt hf)
  have h := (monomial_leading (originIdeal k K) x y hx hy error b).2.2
  have mul (z : Fin d→Ambient k K) : aeval z (monomial b (coeff b f))=
      MvPolynomial.C (coeff b f)*monomialValue z b := by
    rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [monomialValue]
  rw [mul,mul,←mul_sub]
  exact ((originIdeal k K)^(s+1)).mul_mem_left _ ((Ideal.pow_le_pow_right (by omega)) h)

end
end TightJoints.Varieties
