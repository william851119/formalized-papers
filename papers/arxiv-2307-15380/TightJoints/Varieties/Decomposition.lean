import TightJoints.Varieties.Translation
import Mathlib.Data.Fin.VecNotation

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {d k : ℕ}

theorem split_coefficient (D E : Fin d→Ambient k K) (a : Fin k→₀ℕ) (f : Ambient d K)
    (nz : coeff a (aeval (fun j => E j+D j) f) ≠ 0) :
    ∃ b : Fin k→₀ℕ, b≤a ∧ coeff (a-b) (aeval E (translationCoeff D b f))≠0 := by
  classical
  let T := translate D f
  let A := eval₂Hom (aeval (R := K) E).toRingHom (X : Fin k→Ambient k K)
  have expand : aeval (fun j => E j+D j) f =
      ∑b∈T.support,monomial b (1 : K)*aeval E (translationCoeff D b f) := by
    rw [←translate_evaluate]
    change A T=_
    conv_lhs => rw [T.as_sum,map_sum]
    apply sum_congr rfl
    intro b _
    change A (monomial b (coeff b T))=monomial b 1*aeval E (coeff b T)
    rw [show A (monomial b (coeff b T))=_ from eval₂Hom_monomial ..,monic_monomial_eq,mul_comm]
    rfl
  by_contra! dead
  apply nz
  rw [expand,coeff_sum]
  apply sum_eq_zero
  intro b _
  rw [coeff_monomial_mul']
  split_ifs with le
  · simp [dead b le]
  · rfl

/-- A nonvanishing coefficient of the sum of the local parametrizations
gives one nonzero composition, with total differential order exactly the
degree of that coefficient. -/
theorem extract_mixed {s : ℕ} (D : Fin s→Fin d→Ambient k K) (a : Fin k→₀ℕ)
    (p : Point d K) (f : Ambient d K)
    (nz : coeff a (aeval (fun j => MvPolynomial.C (p j)+∑ i,D i j) f)≠0) :
    ∃ b : Fin s→(Fin k→₀ℕ), (∑i,(b i).degree)=a.degree ∧
      eval p ((List.ofFn (fun i => translationCoeff (D i) (b i))).prod f)≠0 := by
  classical
  induction s generalizing a f with
  | zero =>
    have eq : aeval (R := K) (fun j : Fin d => MvPolynomial.C (p j) : Fin d→Ambient k K) f =
        MvPolynomial.C (eval p f) := by
      have h : (aeval (R := K) (fun j : Fin d => MvPolynomial.C (p j) : Fin d→Ambient k K)).toRingHom=
          MvPolynomial.C.comp (eval p) := by
        apply MvPolynomial.ringHom_ext <;> intro j <;> simp
      exact DFunLike.congr_fun h f
    simp only [univ_eq_empty,sum_empty,add_zero,eq,coeff_C] at nz
    have zero : a=0 := by by_contra h; simp [Ne.symm h] at nz
    subst a
    refine ⟨Fin.elim0,by simp,?_⟩
    simpa using nz
  | succ s ih =>
    let E (j : Fin d) : Ambient k K := MvPolynomial.C (p j)+∑ i : Fin s,D i.castSucc j
    have add (j) : MvPolynomial.C (p j)+∑i,D i j=E j+D (Fin.last s) j := by
      rw [Fin.sum_univ_castSucc]; exact (add_assoc ..).symm
    simp only [add] at nz
    obtain ⟨c,le,nonzero⟩ := split_coefficient _ _ _ _ nz
    obtain ⟨b,degrees,live⟩ := ih (fun i => D i.castSucc) (a-c) (translationCoeff (D (Fin.last s)) c f) nonzero
    refine ⟨Fin.snoc b c,?_,?_⟩
    · rw [Fin.sum_univ_castSucc,Fin.snoc_last]
      simp only [Fin.snoc_castSucc,degrees]
      exact (map_add Finsupp.degree (a-c) c).symm.trans (congrArg Finsupp.degree (tsub_add_cancel_of_le le))
    · rw [List.ofFn_succ']
      simpa [Fin.snoc_castSucc,Fin.snoc_last] using live

end
end TightJoints.Varieties
