import Nikodym.AffineGeometry
import Nikodym.Extremal
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace Nikodym

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {d : ℕ}

/-- Parameter zero is the matched point, including for a line originally
presented with a different choice of base point. -/
theorem matchingIn_full_space (E : Type*) [Field E] [Algebra K E]
    (P : Finset (Point K d)) (h : IsInducedMatching (P : Set (Point K d))) :
    Nonempty (MatchingIn (affineZeroLocus (⊥ : Ideal (GridPolynomial E d))) P) := by
  classical
  obtain ⟨L,_,inc⟩ := h
  choose b v nv lines using fun p : P ↦ (L p).property
  have same (p : P) : p.val ∈ (L p).val := (inc p p).mpr rfl
  have param (p : P) : ∃ t : K, b p+t • v p=p.val := by
    have mem := same p
    rw [lines p] at mem
    exact mem
  choose t ht using param
  refine ⟨⟨v,nv,?_,?_⟩⟩
  · intro _ _ f hf
    simp [(show f=0 from hf)]
  · intro p u hu
    have actual : linePoint p.val (v p) u ∈ (L p).val := by
      rw [lines p]
      refine ⟨t p+u,?_⟩
      change b p + (t p+u) • v p = _
      rw [add_smul,← add_assoc,ht]
      rfl
    have eq := (inc p ⟨_,hu⟩).mp actual
    have eqp := congrArg Subtype.val eq
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (nv p)
    have scalar := congrFun eqp j
    change p.val j + u*v p j = p.val j at scalar
    have prod : u*v p j = 0 := add_left_cancel (scalar.trans (add_zero _).symm)
    exact (mul_eq_zero.mp prod).resolve_right hj

theorem full_space_hilbert (E : Type*) [Field E] (d D : ℕ) :
    hilbertFunctionNat (⊥ : Ideal (GridPolynomial E d)) D = (D+d).choose d := by
  rw [hilbertFunctionNat_eq_standard]
  have eq : standardThrough (⊥ : Ideal (GridPolynomial E d)) D = {a | a.degree ≤ D} := by
    ext a
    simp [standardThrough,IsStandard]
  rw [eq]
  exact card_degree_le_exponents d D

theorem full_space_multiplicity (E : Type*) [Field E] (d : ℕ) :
    affineMultiplicity (⊥ : Ideal (GridPolynomial E d)) = 1 := by
  classical
  let I : Ideal (GridPolynomial E d) := ⊥
  have h : Polynomial.preHilbertPoly ℚ d 0 = affineHilbertPolynomial I := by
    apply affineHilbertPolynomial_unique I
    refine ⟨0,fun D _ ↦ ?_⟩
    rw [Polynomial.preHilbertPoly_eq_choose_sub_add _ _ (Nat.zero_le D),Nat.sub_zero,full_space_hilbert]
  change (affineHilbertPolynomial I).natDegree.factorial * ((affineHilbertPolynomial I).leadingCoeff : ℚ) = 1
  rw [← h,Polynomial.natDegree_preHilbertPoly,Polynomial.leadingCoeff_preHilbertPoly]
  exact mul_inv_cancel₀ (by positivity)

theorem full_space_trdeg (E : Type*) [Field E] (d : ℕ) :
    Algebra.trdeg E (GridPolynomial E d ⧸ (⊥ : Ideal (GridPolynomial E d))) = d := by
  rw [(AlgEquiv.quotientBot E (GridPolynomial E d)).trdeg_eq]
  simp [GridPolynomial]

end Nikodym
