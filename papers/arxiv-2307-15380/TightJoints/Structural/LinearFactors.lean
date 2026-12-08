import KKEntropy.Joints.Coordinates
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Associated

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

/-- The common coordinate monomial in the homogeneous polynomial of Lemma
4.2. This is formal divisibility over the base field. -/
theorem transverse_product_dvd (T : Finset (Fin d)) (k : ℕ) {g : Poly (Fin d) K}
    (lower : ∀a∈g.support,∀i∈T,k≤a i) :
    (∏i∈T,(X i : Poly (Fin d) K))^k∣g := by
  classical
  let b : Fin d→₀ℕ := (Finsupp.equivFunOnFinite).symm (fun i => if i∈T then k else 0)
  have mono : (∏i∈T,(X i : Poly (Fin d) K))^k=monomial b 1 := by
    rw [monomial_eq,C_1,one_mul,Finsupp.prod_fintype b _ (fun _ => pow_zero _),←Finset.prod_pow]
    change (∏i∈T,(X i : Poly (Fin d) K)^k)=∏i,(X i : Poly (Fin d) K)^(if i∈T then k else 0)
    simp [apply_ite]
  rw [mono,g.as_sum]
  apply Finset.dvd_sum
  intro a ha
  apply monomial_dvd_monomial.mpr
  refine ⟨Or.inr (fun i => ?_),one_dvd _⟩
  change (if i∈T then k else 0)≤a i
  split <;> first | apply lower a ha i ‹_› | exact Nat.zero_le _

private theorem degree_prime {Y : Poly (Fin d) K} (pY : Prime Y) : 0<Y.totalDegree := by
  by_contra! z
  have c := (totalDegree_eq_zero_iff_eq_C).mp (Nat.eq_zero_of_le_zero z)
  have n : Y.coeff 0≠0 := fun h => pY.ne_zero (by rwa [h,C_0] at c)
  exact pY.not_unit (c ▸ (isUnit_iff_ne_zero.mpr n).map (C : K→+*Poly (Fin d) K))

private theorem pow_degree {Y : Poly (Fin d) K} (nz : Y≠0) (k : ℕ) :
    (Y^k).totalDegree=k*Y.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero k nz) nz,ih,Nat.succ_mul]

/-- The last factor comparison on page 26. A transverse linear coordinate
whose kth power divides the whole expression must agree with an old coordinate
up to a nonzero scalar when the residual factor has degree below k. -/
theorem matching_linear_factor (T : Finset (Fin d)) {Y h : Poly (Fin d) K}
    (pY : Prime Y) (nz : h≠0) {k : ℕ} (small : h.totalDegree<k)
    (divides : Y^k∣(∏i∈T,(X i : Poly (Fin d) K))^k*h) :
    ∃i∈T,∃c : K,c≠0 ∧ X i=Y*C c := by
  let A := ∏i∈T,(X i : Poly (Fin d) K)
  have dp := degree_prime pY
  have take : Y∣A := by
    by_contra none
    have tail := pY.pow_dvd_of_dvd_mul_left k (fun h => none (pY.dvd_of_dvd_pow h)) divides
    have bound := totalDegree_le_of_dvd_of_isDomain tail nz
    rw [pow_degree pY.ne_zero] at bound
    exact small.not_ge ((Nat.le_mul_of_pos_right k dp).trans bound)
  obtain ⟨i,hi,u,eq⟩ := (pY.dvd_finsetProd_iff _).mp take
  have unz : u≠0 := fun z => X_ne_zero i (by rwa [z,mul_zero] at eq)
  have deg := congrArg totalDegree eq
  rw [totalDegree_X,totalDegree_mul_of_isDomain pY.ne_zero unz] at deg
  have c := (totalDegree_eq_zero_iff_eq_C).mp (by omega : u.totalDegree=0)
  exact ⟨i,hi,u.coeff 0,fun z => unz (by rwa [z,C_0] at c),by rwa [←c]⟩

theorem transported_variable_prime (e : Poly (Fin d) K ≃ₐ[K] Poly (Fin d) K) (j : Fin d) :
    Prime (e (X j)) := (MulEquiv.prime_iff e).mpr X_prime

end
end TightJoints.Structural
