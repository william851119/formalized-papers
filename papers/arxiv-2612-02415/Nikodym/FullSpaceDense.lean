import Nikodym.FullSpaceCount
import Nikodym.AmbientMatching
import Nikodym.HilbertParameters

/-! The explicit dimension surplus for Taylor interpolation in full affine space. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section

private theorem choose_le_box (d D : ℕ) : (D+d).choose d ≤ (D+1)^d := by
  let encode (m : {a : Fin d →₀ ℕ // a.degree ≤ D}) (i : Fin d) : Fin (D+1) :=
    ⟨m.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans m.property)⟩
  have inj : Function.Injective encode := by
    intro x y eq
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun eq i))
  simpa only [card_degree_le_exponents, Nat.card_eq_fintype_card (α := Fin d → Fin (D+1)),
    Fintype.card_fun, Fintype.card_fin] using Nat.card_le_card_of_injective encode inj

/-- In the dense regime, the integer immediately above C_d q^d/m satisfies
the strict binomial inequality from §2.2. -/
theorem full_space_dense_count (K : Type*) [Field K] [Fintype K] {d m : ℕ} (hd : 1 ≤ d)
    (hm : 0<m) (cap : m ≤ (Fintype.card K)^d)
    (dense : denseConstant d*(Fintype.card K)^(d-1) ≤ m) :
    let q := Fintype.card K
    let n := denseConstant d*q^d/m+1
    (q^d-m)*(n+d-1).choose d < ((q-1)*n+d-1).choose d := by
  let q := Fintype.card K
  let E := K
  let I : Ideal (GridPolynomial E d) := ⊥
  have hq : 2 ≤ q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨n, eqn, hn, hnq, _, margin⟩ := dense_multiplicity_rounded (d := d) (r := d)
    (e := 1) (q := q) hd le_rfl hm (by simpa only [Nat.mul_one] using dense)
  simp only [Nat.mul_one] at eqn margin
  change (q^d-m)*_ < _
  rw [← eqn]
  let lo := (q-1)*n-1
  let hi := q*(n-1)+(q-1)*d
  have grid : q^d*(n+d-1).choose d ≤ hilbertFunctionNat I hi := by
    have h := sum_hilbert_samuel_le I (Finset.univ : Finset (Fin d → K)) n
    simpa [I, hi, q, full_space_jet_dimension _ _ hn] using h
  have small : hilbertFunctionNat I lo ≤ (d+1)*(q*n)^d := by
    have pos := Nat.mul_pos (show 0 < q-1 by omega) hn
    have hc : lo+1 ≤ q*n := by
      rw [show lo+1=(q-1)*n by dsimp [lo]; omega]
      exact Nat.mul_le_mul_right n (Nat.sub_le q 1)
    calc
      _ = (lo+d).choose d := full_space_hilbert E d lo
      _ ≤ (lo+1)^d := choose_le_box d lo
      _ ≤ (q*n)^d := Nat.pow_le_pow_left hc _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right ((q*n)^d) (Nat.succ_le_succ (Nat.zero_le d))
  have gap := dense_hilbert_gap I hq hn hd hnq
  change n*hilbertFunctionNat I hi ≤ (n+growthFactor d*(d+2))*hilbertFunctionNat I lo at gap
  have save : growthFactor d*(d+2)*hilbertFunctionNat I lo < n*(m*(n+d-1).choose d) :=
    (Nat.mul_le_mul_left _ small).trans_lt margin
  have strict : (q^d-m)*(n+d-1).choose d < hilbertFunctionNat I lo := by
    by_contra! bad
    have hg : hilbertFunctionNat I lo + m*(n+d-1).choose d ≤ hilbertFunctionNat I hi := calc
      _ ≤ (q^d-m)*(n+d-1).choose d + m*(n+d-1).choose d := Nat.add_le_add_right bad _
      _ = q^d*(n+d-1).choose d := by rw [← Nat.add_mul, Nat.sub_add_cancel cap]
      _ ≤ _ := grid
    have h := Nat.mul_le_mul_left n hg
    rw [Nat.mul_add] at h
    rw [Nat.add_mul] at gap
    omega
  have hpos := Nat.mul_pos (show 0 < q-1 by omega) hn
  simpa only [I, full_space_hilbert, show lo+d = (q-1)*n+d-1 by dsimp [lo]; omega] using strict

/-- One integral multiplicity simultaneously gives the dimension surplus,
the required vanishing orders and a nonzero polynomial on the matched lines. -/
theorem full_space_dense_polynomial {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    [Infinite E] {d : ℕ} (P : Finset (Fin d → K)) {V : Set (Fin d → E)} (M : MatchingIn V P)
    (hd : 1≤d) (hm : 0<P.card) (dense : denseConstant d*(Fintype.card K)^(d-1) ≤ P.card) :
    let q := Fintype.card K
    let n := denseConstant d*q^d/P.card+1
    ∃ f : GridPolynomial E d, f ≠ 0 ∧ f.totalDegree < (q-1)*n ∧
      (∀ x ∉ P, f ∈ RingHom.ker (eval (liftPoint E x))^n) ∧
      ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  have cap : P.card ≤ (Fintype.card K)^d := by simpa using P.card_le_univ
  exact full_space_polynomial_of_count P M _ (Nat.succ_pos _) (full_space_dense_count K hd hm cap dense)

end
end Nikodym
