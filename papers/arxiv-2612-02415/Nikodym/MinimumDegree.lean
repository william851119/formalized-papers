import Nikodym.AffineGeometry
import Nikodym.HilbertDimension
import Nikodym.ProjectionFunctionFields
import Nikodym.ProjectionPieces
import Nikodym.TangentLower

/-! Projection from a point and the degree of a nondegenerate irreducible variety. -/

namespace Nikodym
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

theorem trdeg_eq_hilbert_degree (I : Ideal (GridPolynomial E d)) [I.IsPrime] :
    Algebra.trdeg E (GridPolynomial E d ⧸ I) = (affineHilbertPolynomial I).natDegree := by
  let c := Algebra.trdeg E (GridPolynomial E d ⧸ I)
  have hc : (c.toNat : Cardinal) = c :=
    Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 (R := E) (S := GridPolynomial E d ⧸ I))
  rw [hilbert_polynomial_degree_eq_trdeg I c.toNat hc.symm]
  exact hc.symm

/-- The local estimate of Lemma 2.7 at the points used as projection centers. -/
def LocalJetLower (E : Type*) [Field E] (d : ℕ) : Prop :=
  ∀ (I : Ideal (GridPolynomial E d)) [I.IsPrime] (p : Fin d → E), p ∈ affineZeroLocus I →
    ∀ n : ℕ, 0 < n → (n+(affineHilbertPolynomial I).natDegree-1).choose
      (affineHilbertPolynomial I).natDegree ≤ hilbertSamuelNat I p n

theorem prime_local_jet_lower [IsAlgClosed E] : LocalJetLower E d := by
  intro I _ p hp n hn
  have locus := vanishingIdeal_affineZeroLocus I
  letI : (vanishingIdeal (affineZeroLocus I)).IsPrime := by rw [locus]; infer_instance
  have dim : ↑(affineHilbertPolynomial I).natDegree ≤ Algebra.trdeg E
      (GridPolynomial E d ⧸ vanishingIdeal (affineZeroLocus I)) := by rw [locus, trdeg_eq_hilbert_degree I]
  simpa only [locus] using local_hilbert_lower (affineZeroLocus I) p hp dim n hn

theorem projected_degree_gap (localJets : LocalJetLower E d) (I : Ideal (GridPolynomial E d))
    [I.IsPrime] (p : Fin d → E) (hp : p ∈ affineZeroLocus I) (j : Fin d)
    (hz : centeredFraction I (coordinateInclusion I) p j ≠ 0)
    (halg : IsAlgebraic (ratioField E (centeredFraction I (coordinateInclusion I) p)
      (centeredFraction I (coordinateInclusion I) p j)) (centeredFraction I (coordinateInclusion I) p j)) :
    let J := projectedIdeal I (coordinateInclusion I) p j
    haveI : J.IsPrime := RingHom.ker_isPrime _
    (affineHilbertPolynomial I).natDegree = (affineHilbertPolynomial J).natDegree ∧
      affineDegree J + 1 ≤ affineDegree I := by
  let J := projectedIdeal I (coordinateInclusion I) p j
  letI : J.IsPrime := RingHom.ker_isPrime _
  change (affineHilbertPolynomial I).natDegree = (affineHilbertPolynomial J).natDegree ∧ _
  have degrees := projected_dimension_algebraic I p j hz halg
  change Algebra.trdeg E (GridPolynomial E d ⧸ I) = Algebra.trdeg E (GridPolynomial E d ⧸ J) at degrees
  rw [trdeg_eq_hilbert_degree I, trdeg_eq_hilbert_degree J] at degrees
  have deg : (affineHilbertPolynomial I).natDegree = (affineHilbertPolynomial J).natDegree := by exact_mod_cast degrees
  refine ⟨deg, ?_⟩
  obtain ⟨A,ha⟩ := affineHilbertPolynomial_eventual I
  obtain ⟨B,hb⟩ := affineHilbertPolynomial_eventual J
  have gap := multiplicity_gap (affineHilbertPolynomial I) (affineHilbertPolynomial J) _ rfl deg.symm
    ⟨max 1 (max A B), by
      intro n hn
      rw [ha n (by omega), hb n (by omega)]
      have jets := localJets I p hp n (by omega)
      have h := projection_hilbert_gap I (coordinateInclusion I) p j hz n
      exact_mod_cast ((Nat.add_le_add_left jets (hilbertFunctionNat J n)).trans h)⟩
  rw [deg] at gap
  have eqI := affineDegree_cast I
  have eqJ := affineDegree_cast J
  unfold affineMultiplicity at eqI eqJ
  rw [deg] at eqI
  rw [← eqI, ← eqJ] at gap
  exact_mod_cast gap

theorem projected_cone_degree (I : Ideal (GridPolynomial E d)) [I.IsPrime]
    (p : Fin d → E) (j : Fin d) (hz : centeredFraction I (coordinateInclusion I) p j ≠ 0)
    (htrans : Transcendental (ratioField E (centeredFraction I (coordinateInclusion I) p)
      (centeredFraction I (coordinateInclusion I) p j)) (centeredFraction I (coordinateInclusion I) p j)) :
    let J := projectedIdeal I (coordinateInclusion I) p j
    haveI : J.IsPrime := RingHom.ker_isPrime _
    (affineHilbertPolynomial I).natDegree = (affineHilbertPolynomial J).natDegree+1 ∧
      affineDegree J = affineDegree I := by
  let J := projectedIdeal I (coordinateInclusion I) p j
  letI : J.IsPrime := RingHom.ker_isPrime _
  have hi : Function.Injective (coordinateInclusion I) := IsFractionRing.injective _ _
  obtain ⟨deg, mult⟩ := accumulated_polynomial (affineHilbertPolynomial I) (affineHilbertPolynomial J)
    (hilbertFunctionNat I) (hilbertFunctionNat J) (affineHilbertPolynomial_ne_zero J)
    (affineHilbertPolynomial_eventual I) (affineHilbertPolynomial_eventual J)
    (fun n => hilbert_projection_sum_eq I (coordinateInclusion I) hi p j hz n
      (ratioField E (centeredFraction I (coordinateInclusion I) p) (centeredFraction I (coordinateInclusion I) p j))
      (fun i => IntermediateField.subset_adjoin E (Set.range (projectionCoordinates I (coordinateInclusion I) p j)) ⟨i,rfl⟩) htrans)
  change affineMultiplicity I = affineMultiplicity J at mult
  rw [← affineDegree_cast I, ← affineDegree_cast J] at mult
  exact ⟨deg, by exact_mod_cast mult.symm⟩

end
end Nikodym
