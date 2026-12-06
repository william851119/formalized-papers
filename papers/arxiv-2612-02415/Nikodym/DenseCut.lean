import Nikodym.HilbertParameters
import Nikodym.ParameterKernel

/-! The dense branch of the cutting-polynomial argument in Lemma 2.2.
The two geometric inputs are exactly Lemmas 2.7 and 2.8. -/

open Finset MvPolynomial
open scoped Classical
namespace Nikodym

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] [Infinite E] {d : ℕ}

omit [Infinite E] in
private theorem hilbert_small_bound {I : Ideal (GridPolynomial E d)} {q n r e : ℕ}
    (hq : 0<q) (hn : 0<n) (he : 0<e) (hrd : r≤d)
    (upper : ∀ t, hilbertFunctionNat I t ≤ e*t^r+r) :
    hilbertFunctionNat I ((q-1)*n-1) ≤ (d+1)*e*(q*n)^r := by
  have hcut : (q-1)*n-1 ≤ q*n := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le q 1))
  have lower : 1 ≤ e*(q*n)^r := Nat.mul_pos he (Nat.pow_pos (Nat.mul_pos hq hn))
  calc
    _ ≤ e*((q-1)*n-1)^r+r := upper _
    _ ≤ e*(q*n)^r+d*(e*(q*n)^r) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcut _))
      (hrd.trans (by simpa using Nat.mul_le_mul_left d lower))
    _ = _ := by ring

omit [Infinite E] [Fintype K] in
private theorem matching_points_on (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) {x : Fin d → K} (hx : x ∈ P) : liftPoint E x ∈ V := by
  have z : linePoint (liftPoint E x) (liftPoint E (M.direction ⟨x,hx⟩)) 0 = liftPoint E x := by
    funext i
    simp [linePoint]
  rw [← z]
  exact M.contained ⟨x,hx⟩ (0:E)

omit [Infinite E] in
/-- The ceiling in the multiplicity choice costs one. The n=1 jet estimate
bounds that cost by an ambient-dimension constant times e q^r. -/
theorem matching_card_from_hilbert (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) {r e : ℕ} (he : 0<e) (hd : 1≤d) (hrd : r≤d)
    (upper : ∀ t, hilbertFunctionNat (vanishingIdeal V) t ≤ e*t^r+r)
    (lower : ∀ x ∈ V, ∀ n : ℕ, 0<n → (n+r-1).choose r ≤ hilbertSamuelNat (vanishingIdeal V) x n) :
    P.card ≤ (d^d+d)*e*(Fintype.card K)^r := by
  let I := vanishingIdeal V
  let q := Fintype.card K
  have hjet : P.card ≤ hilbertFunctionNat I ((q-1)*d) := by
    have h := sum_hilbert_samuel_le I P 1
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at h
    calc
      _ = ∑ _x ∈ P, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
        simpa [Nat.add_comm 1 r] using lower _ (matching_points_on V P M hx) 1 (by decide)
      _ ≤ _ := h
  have bd : ((q-1)*d)^r ≤ q^r*d^d := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le q 1) _) (Nat.pow_le_pow_right hd hrd)
  have pos : 1 ≤ e*q^r := Nat.mul_pos he (Nat.pow_pos Fintype.card_pos)
  calc
    _ ≤ e*((q-1)*d)^r + r := hjet.trans (upper _)
    _ ≤ e*(q^r*d^d) + d*(e*q^r) := Nat.add_le_add (Nat.mul_le_mul_left _ bd)
      (hrd.trans (by simpa using Nat.mul_le_mul_left d pos))
    _ = _ := by change _ = (d^d+d)*e*q^r; ring

/-- Under the Hilbert and Hilbert–Samuel estimates, a dense matching admits
the required polynomial with an explicit constant depending only on d.
The degree bound has been multiplied by the number of matching points. -/
theorem dense_cut_from_hilbert (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) {r e : ℕ} (he : 0<e) (hr : 1≤r) (hrd : r≤d) (hp : 0<P.card)
    (dense : denseConstant d*e*(Fintype.card K)^(r-1) ≤ P.card)
    (upper : ∀ t, hilbertFunctionNat (vanishingIdeal V) t ≤ e*t^r+r)
    (lower : ∀ x ∈ V, ∀ n : ℕ, 0<n → (n+r-1).choose r ≤ hilbertSamuelNat (vanishingIdeal V) x n) :
    ∃ f : GridPolynomial E d, f.totalDegree * P.card ≤
      (denseConstant d+d^d+d)*e*(Fintype.card K)^(r+1) ∧
      (∃ x∈V, eval x f ≠ 0) ∧
      ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  let q := Fintype.card K
  let I := vanishingIdeal V
  have hq : 2≤q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hd := hr.trans hrd
  obtain ⟨n,hn,hnq,hsize,margin⟩ := dense_multiplicity hr hrd hp dense
  let B := Finset.univ.filter fun x : Fin d → K => x ∉ P ∧ liftPoint E x ∈ V
  let j (x : Fin d → K) := hilbertSamuelNat I (liftPoint E x) n
  let lo := (q-1)*n-1
  let hi := q*(n-1)+(q-1)*d
  have disj : Disjoint B P := Finset.disjoint_left.mpr fun x hx => (Finset.mem_filter.mp hx).2.1
  have grid : (∑ x ∈ B, j x) + P.card*(n+r-1).choose r ≤ hilbertFunctionNat I hi := by
    have lp : P.card*(n+r-1).choose r ≤ ∑ x ∈ P, j x := by
      calc
        _ = ∑ _x ∈ P, (n+r-1).choose r := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => lower _ (matching_points_on V P M hx) n hn
    calc
      _ ≤ (∑ x ∈ B, j x) + ∑ x ∈ P, j x := Nat.add_le_add_left lp _
      _ = ∑ x ∈ B ∪ P, j x := (Finset.sum_union disj).symm
      _ ≤ _ := sum_hilbert_samuel_le I (B ∪ P) n
  have gap := dense_hilbert_gap I hq hn hd hnq
  change n*hilbertFunctionNat I hi ≤ (n+growthFactor d*(d+2))*hilbertFunctionNat I lo at gap
  have small := hilbert_small_bound (I := I) (q := q) (by omega) hn he hrd upper
  have saving : growthFactor d*(d+2)*hilbertFunctionNat I lo < n*(P.card*(n+r-1).choose r) :=
    (Nat.mul_le_mul_left _ small).trans_lt margin
  have surplus : (∑ x ∈ B, j x) < hilbertFunctionNat I lo := by
    by_contra! bad
    have h1 := Nat.mul_le_mul_left n ((Nat.add_le_add_right bad _).trans grid)
    rw [Nat.mul_add] at h1
    rw [Nat.add_mul] at gap
    omega
  obtain ⟨f,deg,notZero,lines⟩ := polynomial_from_hilbert_inequality V P M n hn surplus
  refine ⟨f,?_,notZero,lines⟩
  have pop := matching_card_from_hilbert V P M he hd hrd upper lower
  calc
    _ ≤ (q*n)*P.card := Nat.mul_le_mul_right _ (deg.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le q 1)))
    _ = q*(n*P.card) := Nat.mul_assoc _ _ _
    _ ≤ q*(denseConstant d*e*q^r+(d^d+d)*e*q^r) :=
      Nat.mul_le_mul_left _ (hsize.trans (Nat.add_le_add_left pop _))
    _ = _ := by change _ = (denseConstant d+d^d+d)*e*q^(r+1); rw [pow_succ]; ring

end Nikodym
