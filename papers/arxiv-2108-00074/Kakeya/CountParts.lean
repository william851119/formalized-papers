import Kakeya.CountPolynomial
import Kakeya.HighCounts

/-! Polynomial parts of the test-space dimension and the total horizontal degree. -/

namespace Kakeya
open Polynomial Filter Asymptotics Finset
open scoped Topology
noncomputable section

theorem choosePoly_coeff (a d : ℕ) (ha : 0<a) : (choosePoly a d).coeff d = (a:ℝ)^d/d.factorial := by
  calc
    _ = (choosePoly a d).coeff (choosePoly a d).natDegree := congrArg _ (choosePoly_degree a d ha).symm
    _ = _ := coeff_natDegree.trans (choosePoly_lead a d ha)

def weightedChoose (c a d : ℕ) : Polynomial ℝ := C (c:ℝ)*(X*choosePoly a d)

theorem weightedChoose_degree (c a d : ℕ) (ha : 0<a) : (weightedChoose c a d).natDegree ≤ d+1 := by
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  exact natDegree_mul_le.trans (by rw [natDegree_X, choosePoly_degree _ _ ha, Nat.add_comm])

theorem weightedChoose_coeff (c a d : ℕ) (ha : 0<a) :
    (weightedChoose c a d).coeff (d+1) = c*((a:ℝ)^d/d.factorial) := by
  rw [weightedChoose, coeff_C_mul, coeff_X_mul, choosePoly_coeff _ _ ha]

/-- The exact polynomial for (8), using r=qk. -/
def testCountPoly (s q : ℕ) : Polynomial ℝ :=
  weightedChoose ((q-1)*q) (q*q) s + choosePoly (q*q) (s+1)

/-- The polynomial counting the sum of degrees of all horizontal indices below r=qk. -/
def degreeMassPoly (s q : ℕ) : Polynomial ℝ :=
  weightedChoose q q s - choosePoly q (s+1)

theorem testCountPoly_degree (s q : ℕ) (hq : 0<q) : (testCountPoly s q).natDegree ≤ s+1 :=
  (natDegree_add_le _ _).trans (max_le (weightedChoose_degree _ _ _ (Nat.mul_pos hq hq))
    (choosePoly_degree _ _ (Nat.mul_pos hq hq)).le)

theorem degreeMassPoly_degree (s q : ℕ) (hq : 0<q) : (degreeMassPoly s q).natDegree ≤ s+1 :=
  (natDegree_sub_le _ _).trans (max_le (weightedChoose_degree _ _ _ hq) (choosePoly_degree _ _ hq).le)

theorem testCountPoly_coeff (s q : ℕ) (hq : 0<q) : (testCountPoly s q).coeff (s+1) =
    ((q-1)*q : ℕ)*(((q:ℝ)*q)^s/s.factorial) + ((q:ℝ)*q)^(s+1)/(s+1).factorial := by
  rw [testCountPoly, coeff_add, weightedChoose_coeff _ _ _ (Nat.mul_pos hq hq),
    choosePoly_coeff _ _ (Nat.mul_pos hq hq), Nat.cast_mul q q]

theorem degreeMassPoly_coeff (s q : ℕ) (hq : 0<q) : (degreeMassPoly s q).coeff (s+1) =
    q*((q:ℝ)^s/s.factorial) - (q:ℝ)^(s+1)/(s+1).factorial := by
  rw [degreeMassPoly, coeff_sub, weightedChoose_coeff _ _ _ hq, choosePoly_coeff _ _ hq]

theorem testCountPoly_eval (s q k : ℕ) (hq : 0<q) (hk : 0<k) :
    (testCountPoly s q).eval (k:ℝ) = ((testIndices s q (q*k)).card:ℝ) := by
  have hqq := Nat.mul_pos hq hq
  rw [testCountPoly,weightedChoose,eval_add,eval_mul,eval_mul,eval_C,eval_X,
    choosePoly_eval _ _ _ hqq hk, choosePoly_eval _ _ _ hqq hk, card_testIndices _ _ _ hq (Nat.mul_pos hq hk)]
  rw [show q*q*k=q*k*q by ring, show q*k*q+(s+1)-1=q*k*q+s by omega]
  push_cast
  ring

theorem degreeMassPoly_eval (s q k : ℕ) (hq : 0<q) (hk : 0<k) :
    (degreeMassPoly s q).eval (k:ℝ) = (∑ i ∈ boundedExponents s (q*k-1), (i.degree:ℝ)) := by
  have h := Nat.mul_pos hq hk
  have eq := degree_sum_identity s (q*k-1)
  rw [show q*k-1+1=q*k by omega, show q*k-1+s+1=q*k+s by omega, show q*k-1+s=q*k+s-1 by omega] at eq
  rw [degreeMassPoly,weightedChoose,eval_sub,eval_mul,eval_mul,eval_C,eval_X,
    choosePoly_eval _ _ _ hq hk, choosePoly_eval _ _ _ hq hk, show q*k+(s+1)-1=q*k+s by omega]
  have hcast := congrArg (fun z : ℕ => (z:ℝ)) eq
  push_cast at hcast
  linarith only [hcast, mul_assoc (q:ℝ) (k:ℝ) (((q*k+s-1).choose s:ℕ):ℝ)]

theorem test_count_asymptotic (s q : ℕ) (hq : 0<q) :
    (fun k : ℕ => ((testIndices s q (q*k)).card:ℝ) -(testCountPoly s q).coeff (s+1)*(k:ℝ)^(s+1)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^s) := by
  have h := remainder_bigO (testCountPoly s q) (s+1) (testCountPoly_degree s q hq)
  apply h.congr' _ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [testCountPoly_eval _ _ _ hq hk]

end
end Kakeya
