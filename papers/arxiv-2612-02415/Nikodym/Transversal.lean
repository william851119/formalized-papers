import Nikodym.ParameterKernel

/-! The transversal polynomials for the digit construction in §3.4. -/

open MvPolynomial
namespace Nikodym

noncomputable section
variable {K E A : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {k : ℕ}

def slopeTransversal (E : Type*) [Field E] [Algebra K E] (S : Finset A) (red : A → K)
    (i : Fin k) : GridPolynomial E (k+1) :=
  ∏ z ∈ S, let w := X i.succ - C (algebraMap K E (red z)) * X 0
           w^(Fintype.card K)-w

/-- Each allowed slope supplies one factor which vanishes identically on the
completed line. The intercept belongs to K and is fixed by q-Frobenius. -/
theorem slopeTransversal_on_line (S : Finset A) (red : A → K) (i : Fin k)
    (p v : Fin (k+1) → K) (z : A) (hz : z ∈ S) (hv : v i.succ = red z * v 0) :
    lineRestriction (liftPoint E p) (liftPoint E v) (slopeTransversal E S red i) = 0 := by
  classical
  rw [slopeTransversal, map_prod]
  apply Finset.prod_eq_zero hz
  let φ := Polynomial.C.comp (algebraMap K E)
  have c : lineRestriction (liftPoint E p) (liftPoint E v)
      (X i.succ - C (algebraMap K E (red z)) * X 0) = φ (p i.succ - red z * p 0) := by
    simp [lineRestriction,liftPoint,φ,hv]
    ring
  rw [map_sub, map_pow, c, ← map_pow, FiniteField.pow_card, sub_self]

theorem slopeTransversal_degree (S : Finset A) (red : A → K) (i : Fin k) :
    (slopeTransversal E S red i).totalDegree = Fintype.card K * S.card := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  apply le_antisymm
  · unfold slopeTransversal
    apply (totalDegree_finset_prod _ _).trans
    calc
      _ ≤ ∑ _z ∈ S, q := by
        apply Finset.sum_le_sum
        intro z _
        let w : GridPolynomial E (k+1) := X i.succ - C (algebraMap K E (red z)) * X 0
        have dw : w.totalDegree ≤ 1 :=
          (totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))
        apply (totalDegree_sub ..).trans (max_le ?_ (dw.trans hq.le))
        exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left q dw)
      _ = _ := by simp [Nat.mul_comm,q]
  · let v : Fin (k+1) → E := Pi.single i.succ 1
    have vi : v i.succ = 1 := by simp [v]
    have v0 : v 0 = 0 := by simp [v]
    have res : lineRestriction 0 v (slopeTransversal E S red i) =
        ((Polynomial.X : Polynomial E)^q-Polynomial.X)^S.card := by
      simp [slopeTransversal,lineRestriction,vi,v0,q]
    have one : (Polynomial.X : Polynomial E).natDegree < (Polynomial.X ^ q : Polynomial E).natDegree := by
      simpa using hq
    have deg := natDegree_lineRestriction_le (0 : Fin (k+1) → E) v (slopeTransversal E S red i)
    rw [res,Polynomial.natDegree_pow,Polynomial.natDegree_sub_eq_left_of_natDegree_lt one,
      Polynomial.natDegree_X_pow] at deg
    simpa [q,Nat.mul_comm] using deg

end
end Nikodym
