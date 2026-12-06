import Nikodym.BezoutComponents
import Nikodym.BezoutPolynomial
import Nikodym.HilbertDimension

/-! The affine Bézout inequality for the degree of a hypersurface section. -/

open scoped BigOperators
namespace Nikodym

/-- For a proper cut of an irreducible affine variety, the sum of the degrees of
any finite family of distinct components of the expected dimension is at most
the degree of the cutting polynomial times the degree of the variety. -/
theorem bezout_multiplicity {E : Type*} [Field E] {d : ℕ}
    (I : Ideal (GridPolynomial E d)) [I.IsPrime] (f : GridPolynomial E d) (hf : f ∉ I)
    (r : ℕ) (C : Finset (Ideal (GridPolynomial E d)))
    (minimal : ∀ Q ∈ C, Q ∈ (I ⊔ Ideal.span {f}).minimalPrimes)
    (dimI : Algebra.trdeg E (GridPolynomial E d ⧸ I) = r+1)
    (dimC : ∀ Q ∈ C, Algebra.trdeg E (GridPolynomial E d ⧸ Q) = r) :
    ∑ Q ∈ C, affineMultiplicity Q ≤ (f.totalDegree:ℚ)*affineMultiplicity I := by
  classical
  let J := I ⊔ Ideal.span {f}
  let e := f.totalDegree
  obtain ⟨M,comp⟩ := component_filtration J C minimal
  have hd := hilbert_polynomial_degree_eq_trdeg I (r+1) (by simpa using dimI)
  have pd (Q) (hQ : Q ∈ C) : (affineHilbertPolynomial Q).natDegree = r := by
    letI : Q.IsPrime := J.minimalPrimes_isPrime (minimal Q hQ)
    exact hilbert_polynomial_degree_eq_trdeg Q r (dimC Q hQ)
  choose threshold rep using (fun Q : Ideal (GridPolynomial E d) ↦ affineHilbertPolynomial_eventual Q)
  have tail : ∃ N : ℕ, ∀ n ≥ N,
      (∑ Q ∈ C, (affineHilbertPolynomial Q).eval ((n:ℚ)+e)) +
        (affineHilbertPolynomial I).eval ((n:ℚ)+M) ≤
        (affineHilbertPolynomial I).eval ((n:ℚ)+(M+e)) := by
    refine ⟨max (threshold I) (C.sup threshold),fun n hn ↦ ?_⟩
    have hi := (le_max_left (threshold I) (C.sup threshold)).trans hn
    have hc := (le_max_right (threshold I) (C.sup threshold)).trans hn
    have sum : (∑ Q ∈ C, (affineHilbertPolynomial Q).eval ((n:ℚ)+e)) =
        ∑ Q ∈ C, (hilbertFunctionNat Q (n+e):ℚ) := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      rw [← Nat.cast_add,rep Q _ ((Finset.le_sup (f:=threshold) hQ).trans (by omega))]
    rw [sum,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add, rep I (n+M) (by omega),
      rep I (n+(M+e)) (by omega)]
    have cmp : ∑ Q ∈ C, hilbertFunctionNat Q (n+e) ≤ hilbertFunctionNat J (n+M+e) := by
      simpa only [Nat.add_right_comm n e M] using comp (n+e)
    have bound := (Nat.add_le_add_right cmp (hilbertFunctionNat I (n+M))).trans (hypersurface_filtration I f hf (n+M))
    exact_mod_cast (by simpa only [Nat.add_assoc] using bound :
      (∑ Q ∈ C, hilbertFunctionNat Q (n+e)) + hilbertFunctionNat I (n+M) ≤ hilbertFunctionNat I (n+(M+e)))
  have b := bezout_leading_coefficients C affineHilbertPolynomial (affineHilbertPolynomial I) r M e hd pd tail
  calc
    ∑ Q ∈ C, affineMultiplicity Q = ∑ Q ∈ C, (r.factorial:ℚ)*(affineHilbertPolynomial Q).leadingCoeff :=
      Finset.sum_congr rfl fun Q hQ ↦ by rw [affineMultiplicity,pd Q hQ]
    _ ≤ _ := by simpa only [affineMultiplicity,hd,mul_assoc,e] using b

end Nikodym
