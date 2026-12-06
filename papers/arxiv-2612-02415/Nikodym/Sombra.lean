import Nikodym.VeroneseDegree
import Nikodym.ProjectionAtOne

/-! The affine Hilbert function bound of Sombra, proved by point projection
and the Veronese embedding. -/

namespace Nikodym
noncomputable section
variable {E : Type*} [Field E] [IsAlgClosed E] {d : ℕ}

/-- The degree bounds the codimension of the variety in its affine span, plus one. -/
theorem minimum_affine_degree (I : Ideal (GridPolynomial E d)) [I.IsPrime] :
    hilbertFunctionNat I 1 ≤ affineDegree I + (affineHilbertPolynomial I).natDegree := by
  suffices ∀ k : ℕ, ∀ (J : Ideal (GridPolynomial E d)) [J.IsPrime], hilbertFunctionNat J 1 = k →
      k ≤ affineDegree J + (affineHilbertPolynomial J).natDegree from this _ I rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I _ hI
    by_cases small : k ≤ 1
    · have pos := affineDegree_pos I
      omega
    obtain ⟨p, hp⟩ := affineZeroLocus_nonempty I
    obtain ⟨j, hz⟩ := exists_centeredFraction_ne I p (by omega)
    let J := projectedIdeal I (coordinateInclusion I) p j
    letI : J.IsPrime := RingHom.ker_isPrime _
    have step : hilbertFunctionNat I 1 = hilbertFunctionNat J 1 + 1 := projection_hilbert_one I p hp j hz
    have bound := ih _ (by omega : hilbertFunctionNat J 1 < k) J rfl
    let z := centeredFraction I (coordinateInclusion I) p j
    let F := ratioField E (centeredFraction I (coordinateInclusion I) p) z
    by_cases alg : IsAlgebraic F z
    · obtain ⟨dim, deg⟩ := projected_degree_gap prime_local_jet_lower I p hp j hz alg
      change (affineHilbertPolynomial I).natDegree = (affineHilbertPolynomial J).natDegree at dim
      change affineDegree J + 1 ≤ affineDegree I at deg
      omega
    · obtain ⟨dim, deg⟩ := projected_cone_degree I p j hz alg
      change (affineHilbertPolynomial I).natDegree = (affineHilbertPolynomial J).natDegree + 1 at dim
      change affineDegree J = affineDegree I at deg
      omega

/-- Lemma 2.8 for every nonnegative degree, before or after polynomial stabilization. -/
theorem sombra_hilbert_bound (I : Ideal (GridPolynomial E d)) [I.IsPrime] (D : ℕ) :
    hilbertFunctionNat I D ≤ affineDegree I * D ^ (affineHilbertPolynomial I).natDegree +
      (affineHilbertPolynomial I).natDegree := by
  cases D with
  | zero =>
    rw [hilbert_at_zero]
    by_cases hd : (affineHilbertPolynomial I).natDegree = 0
    · simpa [hd] using affineDegree_pos I
    · omega
  | succ D =>
    letI := veroneseIdeal_isPrime I (D+1)
    have bound := minimum_affine_degree (veroneseIdeal I (D+1))
    rw [veronese_hilbert I _ (Nat.succ_pos D), one_mul, veronese_affineDegree I _ (Nat.succ_pos D),
      veronese_hilbert_degree I _ (Nat.succ_pos D)] at bound
    exact bound

theorem sombra_hilbert_bound_dimension (I : Ideal (GridPolynomial E d)) [I.IsPrime] (r : ℕ)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ I) = r) (D : ℕ) :
    hilbertFunctionNat I D ≤ affineDegree I * D ^ r + r := by
  simpa only [hilbert_polynomial_degree_eq_trdeg I r dim] using sombra_hilbert_bound I D

end
end Nikodym
