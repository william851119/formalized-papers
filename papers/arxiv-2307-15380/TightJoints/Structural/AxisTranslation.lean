import TightJoints.Structural.AffinePull
import TightJoints.Structural.TransverseRoots

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

private def collapse {A : Type*} [CommRing A] (i : Fin d) :
    Poly (Fin d) A →+* Polynomial A :=
  eval₂Hom Polynomial.C (fun j => if j=i then Polynomial.X else 0)

private theorem collapse_coeff {A : Type*} [CommRing A] (i : Fin d) (k : ℕ) (g : Poly (Fin d) A) :
    ((collapse i) g).coeff k=g.coeff (Finsupp.single i k) := by
  classical
  rw [g.as_sum,map_sum,Polynomial.finsetSum_coeff,coeff_sum]
  apply sum_congr rfl
  intro b _
  have cm (c : A) : collapse i (monomial b c)=
      if b=Finsupp.single i (b i) then Polynomial.monomial (b i) c else 0 := by
    rw [monomial_eq,Finsupp.prod_fintype b _ (fun _ => pow_zero _),map_mul,map_prod]
    simp only [collapse,eval₂Hom_C,map_pow]
    split_ifs with eq
    · rw [prod_eq_single i]
      · simp [Polynomial.C_mul_X_pow_eq_monomial]
      · intro j _ h
        have bj : b j=0 := by simpa [Finsupp.single_apply,Ne.symm h] using DFunLike.congr_fun eq j
        simp [bj]
      · simp
    · obtain ⟨j,hj,nz⟩ : ∃j,j≠i ∧ b j≠0 := by
        by_contra! h
        exact eq (by ext j; by_cases e : j=i <;> simp [e,h j])
      rw [prod_eq_zero (mem_univ j) (by simp [hj,nz]),mul_zero]
  rw [cm,coeff_monomial]
  by_cases eq : b=Finsupp.single i (b i)
  · rw [if_pos eq,Polynomial.coeff_monomial]
    by_cases h : b i=k
    · have e : b=Finsupp.single i k := h ▸ eq
      simp [e]
    · have ne : b≠Finsupp.single i k := fun e => h (by simpa using DFunLike.congr_fun e i)
      simp [h,ne]
  · have ne : b≠Finsupp.single i k := by
      intro e
      have hi : b i=k := by simpa using DFunLike.congr_fun e i
      exact eq (by rw [hi,e])
    simp [eq,ne]

/-- Translate by a formal multiple of the selected axis. The resulting
polynomial in T has Hasse directional derivatives for its coefficients. -/
private def formalAxis (i : Fin d) : Poly (Fin d) K→+*Polynomial (Poly (Fin d) K) :=
  (collapse i).comp expansion.toRingHom

private theorem formalAxis_X (i l : Fin d) :
    formalAxis i (X l : Poly (Fin d) K)=Polynomial.C (X l)+(if l=i then Polynomial.X else 0) := by
  simp [formalAxis,collapse,expansion]

private theorem formalAxis_C (i : Fin d) (v : K) :
    formalAxis i (C v)=Polynomial.C (C v) := by simp [formalAxis,collapse,expansion,algebraMap_eq]

private theorem formalAxis_coeff (i : Fin d) (k : ℕ) (f : Poly (Fin d) K) :
    (formalAxis i f).coeff k=hasse (Finsupp.single i k) f :=
  collapse_coeff i k (expansion f)

/-- Hasse differentiation along the common axis commutes with the linear
change of basis. The direction vector is the same for both marked lines. -/
theorem axis_hasse_pull (A : (Fin d→K) ≃ₗ[K] (Fin d→K)) (i j : Fin d)
    (same : A (axis i)=axis j) (k : ℕ) (f : Poly (Fin d) K) :
    hasse (Finsupp.single i k) (pull A.toAffineEquiv f)=
      pull A.toAffineEquiv (hasse (Finsupp.single j k) f) := by
  let e := pull A.toAffineEquiv
  have compatible : (formalAxis i).comp e.toRingEquiv.toRingHom =
      (Polynomial.mapRingHom e.toRingEquiv.toRingHom).comp (formalAxis j) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change formalAxis i (e (algebraMap K _ c))=Polynomial.map _ (formalAxis j (C c))
      rw [AlgEquiv.commutes,algebraMap_eq,formalAxis_C,formalAxis_C,Polynomial.map_C]
      exact congrArg Polynomial.C (e.commutes c).symm
    · intro l
      change formalAxis i (pull A.toAffineEquiv (X l))=Polynomial.map _ (formalAxis j (X l))
      rw [formalAxis_X,pull_X,map_add,map_sum,Polynomial.map_add,Polynomial.map_C]
      change _=Polynomial.C (pull A.toAffineEquiv (X l))+_
      rw [pull_X,map_add,map_sum]
      simp only [map_mul,formalAxis_C,formalAxis_X,mul_add,sum_add_distrib,mul_ite,
        mul_zero,Finset.sum_ite_eq',mem_univ,if_true,LinearEquiv.coe_toAffineEquiv,
        map_zero,Pi.zero_apply,zero_add]
      have eq : A.toAffineEquiv.linear (axis i) l=(axis j : Fin d→K) l := congrFun same l
      by_cases h : l=j
      · subst l
        rw [eq]; simp [axis]
      · rw [eq]; simp [axis,h]
  have h := DFunLike.congr_fun compatible f
  change formalAxis i (e f)=Polynomial.map _ (formalAxis j f) at h
  have coeff := congrArg (fun g : Polynomial (Poly (Fin d) K) => g.coeff k) h
  rw [formalAxis_coeff,Polynomial.coeff_map,formalAxis_coeff] at coeff
  exact coeff

end
end TightJoints.Structural
