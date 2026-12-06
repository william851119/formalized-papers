import Nikodym.AffineGeometry
import Nikodym.Bezout
import Nikodym.MatchingBase
import Nikodym.UpperExponent

/-! The dimension induction in Theorem 2.1, with Krull's theorem and Bézout's
inequality applied to the minimal components of the actual cut. -/

namespace Nikodym

open MvPolynomial

variable {K E : Type*} [Field K] [Fintype K] [Field E] [IsAlgClosed E] [Algebra K E] {d : ℕ}

omit [IsAlgClosed E] in
private theorem directed_degree_le (I : Ideal (GridPolynomial E d)) (r : ℕ)
    (h : Algebra.trdeg E (GridPolynomial E d ⧸ I) = r) : r ≤ d := by
  have le := trdeg_le_of_surjective (Ideal.Quotient.mkₐ E I) Ideal.Quotient.mk_surjective
  rw [h] at le
  simpa [GridPolynomial] using le

theorem induction_from_cut (C : ℕ) (hC : 1 ≤ C)
    (cut : ∀ (V : Set (Fin d → E)) [(Nikodym.vanishingIdeal V).IsPrime]
      (P : Finset (Fin d → K)) (M : MatchingIn V P) (r : ℕ), 2 ≤ r → r ≤ d →
      Algebra.trdeg E (GridPolynomial E d ⧸ Nikodym.vanishingIdeal V) = r →
        ∃ f : GridPolynomial E d, f.totalDegree*P.card ≤ C*affineDegree (Nikodym.vanishingIdeal V)*Fintype.card K^(r+1) ∧
          f ∉ Nikodym.vanishingIdeal V ∧
          ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0)
    (r : ℕ) (V : Set (Fin d → E)) [(Nikodym.vanishingIdeal V).IsPrime]
    (P : Finset (Fin d → K)) (M : MatchingIn V P)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ Nikodym.vanishingIdeal V) = r) :
    (P.card:ℝ) ≤ C*(Fintype.card K:ℝ)^upperExponent r*(affineMultiplicity (Nikodym.vanishingIdeal V):ℝ) := by
  classical
  let q := Fintype.card K
  have qpos : (0:ℝ) < q := by exact_mod_cast Fintype.card_pos
  have Cpos : (1:ℝ) ≤ C := by exact_mod_cast hC
  induction r generalizing V P with
  | zero =>
    have card := zero_dimensional_matching V P M (by simpa using dim)
    rw [card,Nat.cast_zero]
    have ep : (0:ℝ) < (affineMultiplicity (Nikodym.vanishingIdeal V):ℝ) := by exact_mod_cast affineMultiplicity_pos _
    positivity
  | succ r ih =>
    let I := Nikodym.vanishingIdeal V
    have ep : (0:ℝ) < (affineMultiplicity I:ℝ) := by exact_mod_cast affineMultiplicity_pos I
    by_cases small : r = 0
    · subst r
      have card := curve_matching V P M (by simpa using dim)
      have one : (1:ℝ) ≤ (affineDegree I:ℝ) := by exact_mod_cast affineDegree_pos I
      rw [show upperExponent (0+1) = 0 from by norm_num [upperExponent],Real.rpow_zero,mul_one]
      have eq : (affineDegree I:ℝ) = (affineMultiplicity I:ℝ) := by exact_mod_cast affineDegree_cast I
      exact (show (P.card:ℝ) ≤ 1 by exact_mod_cast card).trans (one_le_mul_of_one_le_of_one_le Cpos (eq ▸ one))
    obtain ⟨f,hf,fn,fl⟩ := cut V P M (r+1) (by omega) (directed_degree_le _ _ dim) dim
    obtain ⟨S,part,hS,matchPart,count⟩ := matching_components V P M f fl
    let J := I ⊔ Ideal.span {f}
    have cd (Q : Ideal (GridPolynomial E d)) (hq : Q ∈ S) :
        Algebra.trdeg E (GridPolynomial E d ⧸ Q) = r := by
      have eq := cut_component_dimension I Q f fn ((hS Q).mp hq)
      rw [dim] at eq
      have le := self_le_add_right (Algebra.trdeg E (GridPolynomial E d ⧸ Q)) 1
      have finite := (le.trans_eq eq).trans_lt (Cardinal.natCast_lt_aleph0 (n:=r+1))
      have rd := Cardinal.cast_toNat_of_lt_aleph0 finite
      rw [← rd] at eq ⊢
      exact_mod_cast (show (Algebra.trdeg E (GridPolynomial E d ⧸ Q)).toNat = r by exact Nat.add_right_cancel (by exact_mod_cast eq : _ + 1 = r+1))
    have bez := bezout_multiplicity I f fn r S (fun Q h ↦ (hS Q).mp h) (by simpa using dim) cd
    have each (Q : Ideal (GridPolynomial E d)) (hq : Q ∈ S) :
        ((part Q).card : ℝ) ≤ C*(q:ℝ)^upperExponent r*(affineMultiplicity Q:ℝ) := by
      haveI : Q.IsPrime := J.minimalPrimes_isPrime ((hS Q).mp hq)
      have zero := vanishingIdeal_affineZeroLocus Q
      haveI : (Nikodym.vanishingIdeal (affineZeroLocus Q)).IsPrime := by rw [zero]; infer_instance
      have b := ih (affineZeroLocus Q) (part Q) (matchPart Q hq).some (by rw [zero]; exact cd Q hq)
      simpa only [zero] using b
    apply matching_square_estimate r q C (affineMultiplicity I) f.totalDegree P.card qpos
      (Nat.cast_nonneg C) ep.le (Nat.cast_nonneg _)
    · calc
        _ = ∑ Q ∈ S, ((part Q).card:ℝ) := by exact_mod_cast count
        _ ≤ ∑ Q ∈ S, C*(q:ℝ)^upperExponent r*(affineMultiplicity Q:ℝ) :=
          Finset.sum_le_sum each
        _ = C*(q:ℝ)^upperExponent r*∑ Q ∈ S, (affineMultiplicity Q:ℝ) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast bez) (by positivity)
    · rw [← affineDegree_cast I]
      exact_mod_cast hf

end Nikodym
