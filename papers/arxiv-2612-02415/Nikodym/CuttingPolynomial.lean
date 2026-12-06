import Nikodym.Sombra
import Nikodym.CuttingCriterion

/-! The polynomial cutting lemma for an irreducible affine variety and an induced matching. -/

namespace Nikodym
open MvPolynomial
variable {K E : Type*} [Field K] [Fintype K] [Field E] [IsAlgClosed E] [Algebra K E] {d r : ℕ}

/-- Lemma 2.2. The polynomial vanishes identically on each geometric matched
line and takes a nonzero value at some point of the variety. -/
theorem cutting_polynomial (V : Set (Fin d → E)) [(vanishingIdeal V).IsPrime]
    (P : Finset (Fin d → K)) (M : MatchingIn V P) (hr : 2 ≤ r)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = r) :
    ∃ f : GridPolynomial E d, f.totalDegree * P.card ≤
      (2*denseConstant d+d^d+d)*affineDegree (vanishingIdeal V)*Fintype.card K^(r+1) ∧
      (∃ x ∈ V, eval x f ≠ 0) ∧
      ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  let I := vanishingIdeal V
  have rd := hilbert_degree_le_ambient I
  rw [hilbert_polynomial_degree_eq_trdeg I r dim] at rd
  exact cut_from_hilbert_bounds V P M hr rd (affineDegree_pos I) dim.symm
    (sombra_hilbert_bound_dimension I r dim) (fun p hp n hn => local_hilbert_lower V p hp dim.ge n hn)

end Nikodym
