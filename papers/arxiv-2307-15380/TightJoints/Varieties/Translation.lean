import TightJoints.Varieties.Coefficients
import TightJoints.Curves.PrincipalSymbol

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

/-- Substitute the parameter polynomials into the increment variables of
the ambient Hasse expansion. The coefficients remain ambient polynomials. -/
def translate (D : Fin d→Ambient k K) : Ambient d K →ₐ[K] MvPolynomial (Fin k) (Ambient d K) :=
  ((aeval (R := Ambient d K) (fun j => map (MvPolynomial.C : K →+* Ambient d K) (D j))).restrictScalars K).comp Kakeya.expansion

@[simp] theorem translate_X (D : Fin d→Ambient k K) (j : Fin d) :
    translate D (X j)=MvPolynomial.C (X j)+map MvPolynomial.C (D j) := by
  simp [translate,Kakeya.expansion]

def translationCoeff (D : Fin d→Ambient k K) (a : Fin k →₀ ℕ) : End K (Ambient d K) :=
  ((lcoeff (Ambient d K) a).restrictScalars K).comp (translate D).toLinearMap

theorem translate_expand (D : Fin d→Ambient k K) (f : Ambient d K) :
    translate D f = ∑ b∈(Kakeya.expansion f).support,
      MvPolynomial.C (Kakeya.hasse b f)*map MvPolynomial.C (monomialValue D b) := by
  let T := aeval (R := Ambient d K) (fun j => map (MvPolynomial.C : K →+* Ambient d K) (D j))
  change T (Kakeya.expansion f) = _
  rw [Kakeya.taylor_identity f,map_sum]
  apply sum_congr (by rw [←Kakeya.taylor_identity])
  intro b _
  simp [T,monomial_eq,monomialValue,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem translation_order (D : Fin d→Ambient k K) (center : ∀ j,D j∈originIdeal k K)
    (a : Fin k →₀ ℕ) : translationCoeff D a ∈ operators d K a.degree := by
  classical
  let w (b : Fin d →₀ ℕ) := coeff a (monomialValue D b)
  have eq : translationCoeff D a = ∑b∈Kakeya.boundedExponents d a.degree,w b • Kakeya.hasse b := by
    apply LinearMap.ext
    intro f
    change coeff a (translate D f)=_
    rw [translate_expand,coeff_sum]
    simp only [coeff_C_mul,coeff_map,LinearMap.sum_apply,LinearMap.smul_apply]
    let S := (Kakeya.expansion f).support
    let A := Kakeya.boundedExponents d a.degree
    let u (b : Fin d→₀ℕ) := w b • Kakeya.hasse b f
    have term (b) : Kakeya.hasse b f * MvPolynomial.C (coeff a (monomialValue D b)) = u b := by
      simp [u,w,Algebra.smul_def,mul_comm]
    simp only [term]
    change ∑b∈S,u b = ∑b∈A,u b
    calc
      _ = ∑b∈S∪A,u b := sum_subset subset_union_left fun b _ hb => by
        have h : Kakeya.hasse b f=0 := notMem_support_iff.mp hb
        simp [u,h]
      _ = _ := (sum_subset subset_union_right fun b _ hb => by
        have large : a.degree<b.degree := by simpa [A] using hb
        have van := (monomial_leading (originIdeal k K) D D center center
          (fun j => by simp) b).1
        simp [u,w,low_coeff_zero large van]).symm
  rw [eq]
  exact (operators ..).sum_mem fun b hb => (operators ..).smul_mem _ (hasse_mem (Kakeya.mem_boundedExponents.mp hb))

/-- Substitution of a second list of displacements composes the two
translations, including all terms in positive characteristic. -/
theorem translate_evaluate (D E : Fin d→Ambient k K) (f : Ambient d K) :
    eval₂Hom (aeval E).toRingHom X (translate D f) = aeval (fun j => E j+D j) f := by
  let A := eval₂Hom (aeval (R := K) E).toRingHom (X : Fin k→Ambient k K)
  have maps (g : Ambient k K) : A (map MvPolynomial.C g) = g := by
    have eq : A.comp (map (MvPolynomial.C : K →+* Ambient d K)) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> intro j <;> simp [A]
    exact DFunLike.congr_fun eq g
  have eq : A.comp (translate D).toRingHom = (aeval (fun j => E j+D j)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change A ((translate D) (algebraMap K _ c))=_
      rw [AlgHom.commutes]; simp [A,algebraMap_eq]
    · intro j
      change A (translate D (X j))=_
      rw [translate_X,map_add,maps]
      simp [A]
  exact DFunLike.congr_fun eq f

theorem eval_translationCoeff (D : Fin d→Ambient k K) (a : Fin k→₀ℕ)
    (p : Point d K) (f : Ambient d K) : eval p (translationCoeff D a f) =
      coeff a (aeval (fun j => MvPolynomial.C (p j)+D j) f) := by
  let E (j : Fin d) : Ambient k K := MvPolynomial.C (p j)
  have eq : (aeval (R := K) E).toRingHom=MvPolynomial.C.comp (eval p) := by
    apply MvPolynomial.ringHom_ext <;> intro j <;> simp [E]
  change eval p (coeff a (translate D f))=_
  rw [←coeff_map,←translate_evaluate D E,eq,←map_eq_eval₂Hom_C_comp]

end
end TightJoints.Varieties
