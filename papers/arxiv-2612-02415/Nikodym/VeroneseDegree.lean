import Nikodym.MinimumDegree
import Nikodym.Veronese

/-! Veronese degree and finite-dimensional geometry used in the Hilbert bound. -/

namespace Nikodym
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

theorem veroneseIdeal_isPrime (I : Ideal (GridPolynomial E d)) [I.IsPrime] (D : ℕ) :
    (veroneseIdeal I D).IsPrime := RingHom.ker_isPrime _

theorem veronese_hilbert_degree (I : Ideal (GridPolynomial E d)) (D : ℕ) (hD : 0 < D) :
    (affineHilbertPolynomial (veroneseIdeal I D)).natDegree = (affineHilbertPolynomial I).natDegree := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [veronese_hilbert_polynomial I D hD, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hd, mul_one]

theorem veronese_affineDegree (I : Ideal (GridPolynomial E d)) [I.IsPrime] (D : ℕ) (hD : 0 < D) :
    letI := veroneseIdeal_isPrime I D
    affineDegree (veroneseIdeal I D) = affineDegree I * D ^ (affineHilbertPolynomial I).natDegree := by
  letI := veroneseIdeal_isPrime I D
  have he := veronese_multiplicity I D hD
  rw [← affineDegree_cast I, ← affineDegree_cast (veroneseIdeal I D)] at he
  exact_mod_cast he

theorem hilbert_degree_le_ambient (I : Ideal (GridPolynomial E d)) [I.IsPrime] :
    (affineHilbertPolynomial I).natDegree ≤ d := by
  have h := trdeg_le_of_surjective (Ideal.Quotient.mkₐ E I) (Ideal.Quotient.mk_surjective (I := I))
  change Algebra.trdeg E (GridPolynomial E d ⧸ I) ≤ Algebra.trdeg E (MvPolynomial (Fin d) E) at h
  rw [trdeg_eq_hilbert_degree I] at h
  simpa using h

end
end Nikodym
