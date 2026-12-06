import Nikodym.AffineGeometry
import Nikodym.ProjectionFunctionFields
import Nikodym.ProjectionPieces

/-! Existence of a direction of projection and the exact degree-one rank. -/

namespace Nikodym
open MvPolynomial

variable {E : Type*} [Field E] {d : ℕ} (I : Ideal (GridPolynomial E d)) [I.IsPrime]

/-- If all centered coordinates vanish in the function field, every polynomial
class is its scalar value at the center. -/
theorem exists_centeredFraction_ne (p : Fin d → E) (large : 1 < hilbertFunctionNat I 1) :
    ∃ j, centeredFraction I (coordinateInclusion I) p j ≠ 0 := by
  by_contra! zero
  let ι := coordinateInclusion I
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have scalar : ι.comp (Ideal.Quotient.mkₐ E I) =
      (Algebra.ofId E (coordinateFraction I)).comp (aeval (R:=E) p) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    change ι (Ideal.Quotient.mk I (X i)) = algebraMap E (coordinateFraction I) (p i)
    have zi : ι (Ideal.Quotient.mk I (X i)) - algebraMap E (coordinateFraction I) (p i) = 0 := zero i
    exact sub_eq_zero.mp zi
  have le : boundedClasses I 1 ≤ boundedClasses I 0 := by
    rintro _ ⟨f,_,rfl⟩
    let a := aeval (R:=E) p f
    refine ⟨C a,(mem_restrictTotalDegree ..).mpr (by simp),hi ?_⟩
    have same : ι ((Ideal.Quotient.mkₐ E I) f) = algebraMap E _ a := DFunLike.congr_fun scalar f
    exact (ι.commutes a).trans same.symm
  letI : Module.Finite E (boundedClasses I 0) := by unfold boundedClasses; infer_instance
  have h : hilbertFunctionNat I 1 ≤ hilbertFunctionNat I 0 := Submodule.finrank_mono le
  rw [hilbert_at_zero] at h
  omega

/-- Projection from a closed point removes exactly one independent linear
coordinate, as seen by the ambient and projected Hilbert functions. -/
theorem projection_hilbert_one (p : Fin d → E) (hp : p ∈ affineZeroLocus I) (j : Fin d)
    (nz : centeredFraction I (coordinateInclusion I) p j ≠ 0) :
    hilbertFunctionNat I 1 = hilbertFunctionNat (projectedIdeal I (coordinateInclusion I) p j) 1 + 1 := by
  let ι := coordinateInclusion I
  let J := projectedIdeal I ι p j
  haveI : J.IsPrime := RingHom.ker_isPrime _
  have low := projection_hilbert_gap I ι p j nz 1
  rw [hilbertSamuel_at_one I hp] at low
  have high := hilbert_projection_sum_le I ι (IsFractionRing.injective _ _) p j nz 1
  change hilbertFunctionNat I 1 ≤ ∑ i ∈ Finset.range (1+1), hilbertFunctionNat J i at high
  rw [Finset.sum_range_succ,Finset.sum_range_one,hilbert_at_zero J] at high
  exact le_antisymm ((Nat.add_comm 1 _).symm ▸ high) low

end Nikodym
