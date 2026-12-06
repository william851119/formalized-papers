import Nikodym.ParameterKernel
import Nikodym.AffineHilbertPolynomial
import Nikodym.HilbertAsymptotics
import Mathlib.RingTheory.Nullstellensatz

/-! Closed points, first jets, and positivity of the degree of a nonempty affine variety. -/

namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

theorem affineZeroLocus_eq_zeroLocus (I : Ideal (GridPolynomial E d)) : affineZeroLocus I = zeroLocus E I := rfl

theorem vanishingIdeal_eq_mathlib (V : Set (Fin d → E)) :
    Nikodym.vanishingIdeal V = MvPolynomial.vanishingIdeal E V := by
  ext f
  exact mem_vanishingIdeal

theorem vanishingIdeal_affineZeroLocus [IsAlgClosed E] (I : Ideal (GridPolynomial E d)) [I.IsPrime] :
    Nikodym.vanishingIdeal (affineZeroLocus I) = I := by
  rw [vanishingIdeal_eq_mathlib, affineZeroLocus_eq_zeroLocus, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]

theorem affineZeroLocus_nonempty [IsAlgClosed E] (I : Ideal (GridPolynomial E d)) [hI : I.IsPrime] :
    (affineZeroLocus I).Nonempty := by
  by_contra! hn
  have hi := vanishingIdeal_affineZeroLocus I
  rw [hn, vanishingIdeal_eq_mathlib, MvPolynomial.vanishingIdeal_empty] at hi
  exact hI.ne_top hi.symm

theorem hilbert_at_zero (I : Ideal (GridPolynomial E d)) [I.IsPrime] : hilbertFunctionNat I 0 = 1 := by
  let f := Algebra.linearMap E (GridPolynomial E d ⧸ I)
  have hr : f.range = boundedClasses I 0 := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨C a, (mem_restrictTotalDegree ..).mpr (by simp), rfl⟩
    · rintro ⟨g,dg,rfl⟩
      have eg := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero ((mem_restrictTotalDegree ..).mp dg))
      exact ⟨coeff 0 g, congrArg (Ideal.Quotient.mk I) eg.symm⟩
  unfold hilbertFunctionNat
  rw [← hr, LinearMap.finrank_range_of_inj (algebraMap E (GridPolynomial E d ⧸ I)).injective, Module.finrank_self]

theorem hilbertSamuel_at_one (I : Ideal (GridPolynomial E d)) {p : Fin d → E}
    (hp : p ∈ affineZeroLocus I) : hilbertSamuelNat I p 1 = 1 := by
  have hI : I ≤ RingHom.ker (eval p) := fun f hf => hp f hf
  have heq : localJetIdeal I p 1 = RingHom.ker (aeval (R := E) p) := by
    change RingHom.ker (eval p)^1 ⊔ I = RingHom.ker (eval p)
    rw [pow_one, sup_eq_left.mpr hI]
  have hsur : Function.Surjective (aeval (R := E) p) := fun a => ⟨C a, by simp⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective hsur
  unfold hilbertSamuelNat
  rw [heq, e.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem hilbertFunctionNat_mono (I : Ideal (GridPolynomial E d)) : Monotone (hilbertFunctionNat I) := by
  intro n m h
  haveI : Module.Finite E (boundedClasses I m) := by unfold boundedClasses; infer_instance
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  intro f hf
  exact (mem_restrictTotalDegree ..).mpr (((mem_restrictTotalDegree ..).mp hf).trans h)

theorem affineHilbertPolynomial_ne_zero (I : Ideal (GridPolynomial E d)) [I.IsPrime] :
    affineHilbertPolynomial I ≠ 0 := by
  obtain ⟨N, hn⟩ := affineHilbertPolynomial_eventual I
  intro hz
  have h := hn N le_rfl
  rw [hz, Polynomial.eval_zero] at h
  have hp := hilbertFunctionNat_mono I (Nat.zero_le N)
  rw [hilbert_at_zero] at hp
  exact_mod_cast (show (hilbertFunctionNat I N : ℚ) ≠ 0 by exact_mod_cast Nat.ne_zero_of_lt hp) h.symm

theorem affineMultiplicity_pos (I : Ideal (GridPolynomial E d)) [I.IsPrime] : 0 < affineMultiplicity I := by
  have h := leadingCoeff_pos_of_nat_tail (affineHilbertPolynomial I) (affineHilbertPolynomial_ne_zero I)
  apply mul_pos (by positivity : (0 : ℚ) < (affineHilbertPolynomial I).natDegree.factorial)
  apply h
  obtain ⟨N, hn⟩ := affineHilbertPolynomial_eventual I
  exact ⟨N, fun n hN => (hn n hN) ▸ Nat.cast_nonneg _⟩

theorem exists_nat_affine_degree (I : Ideal (GridPolynomial E d)) [I.IsPrime] :
    ∃ e : ℕ, 0 < e ∧ (e : ℚ) = affineMultiplicity I := by
  obtain ⟨N, hN⟩ := affineHilbertPolynomial_eventual I
  obtain ⟨e, he⟩ := factorial_leadingCoeff_integral (affineHilbertPolynomial I)
    ⟨N, fun n hn => ⟨hilbertFunctionNat I n, by simpa using hN n hn⟩⟩
  change affineMultiplicity I = (e : ℚ) at he
  have hp := affineMultiplicity_pos I
  rw [he] at hp
  have hpos : 0 < e := by exact_mod_cast hp
  have he' : (e.toNat : ℚ) = e := by exact_mod_cast Int.toNat_of_nonneg hpos.le
  exact ⟨e.toNat, by omega, he'.trans he.symm⟩

/-- Positive integral degree of a prime coordinate ideal, from its affine Hilbert polynomial. -/
def affineDegree (I : Ideal (GridPolynomial E d)) [I.IsPrime] : ℕ := (exists_nat_affine_degree I).choose

theorem affineDegree_pos (I : Ideal (GridPolynomial E d)) [I.IsPrime] : 0 < affineDegree I :=
  (exists_nat_affine_degree I).choose_spec.1

theorem affineDegree_cast (I : Ideal (GridPolynomial E d)) [I.IsPrime] : (affineDegree I : ℚ) = affineMultiplicity I :=
  (exists_nat_affine_degree I).choose_spec.2

end
end Nikodym
