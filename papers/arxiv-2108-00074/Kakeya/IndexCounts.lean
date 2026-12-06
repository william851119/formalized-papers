import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-! Counting nonnegative monomial exponents and the two index sets of §3. -/

namespace Kakeya
open Finset
open scoped Classical
noncomputable section

abbrev Exponent (s : ℕ) := Fin s →₀ ℕ

def boundedExponents (s D : ℕ) : Finset (Exponent s) := (Finsupp.finite_of_degree_le (σ := Fin s) D).toFinset

@[simp] theorem mem_boundedExponents {s D : ℕ} {i : Exponent s} :
    i ∈ boundedExponents s D ↔ i.degree ≤ D := Set.Finite.mem_toFinset _

private theorem degree_cons {s : ℕ} (k : ℕ) (i : Exponent s) :
    (Finsupp.cons k i).degree = k+i.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ]

private def paddedMultiset (s D : ℕ) : {i : Exponent s // i.degree ≤ D} ≃ Sym (Fin (s+1)) D where
  toFun i := ⟨(Finsupp.cons (D-i.val.degree) i.val).toMultiset, (Finsupp.card_toMultiset _).trans
    ((degree_cons ..).trans (Nat.sub_add_cancel i.property))⟩
  invFun m := ⟨m.val.toFinsupp.tail,by
    have h := degree_cons (m.val.toFinsupp 0) m.val.toFinsupp.tail
    rw [Finsupp.cons_tail] at h
    have hm : m.val.toFinsupp.degree = D := (Multiset.toFinsupp_sum_eq _).trans m.property
    omega⟩
  left_inv i := Subtype.ext (by simp)
  right_inv m := by
    apply Subtype.ext
    have h := degree_cons (m.val.toFinsupp 0) m.val.toFinsupp.tail
    rw [Finsupp.cons_tail] at h
    have hm : m.val.toFinsupp.degree = D := (Multiset.toFinsupp_sum_eq _).trans m.property
    change (Finsupp.cons _ m.val.toFinsupp.tail).toMultiset = m.val
    rw [show D-m.val.toFinsupp.tail.degree = m.val.toFinsupp 0 by omega, Finsupp.cons_tail]
    simp

theorem card_boundedExponents (s D : ℕ) : (boundedExponents s D).card = (D+s).choose s := by
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, show ((boundedExponents s D : Finset _) : Set _) = {a : Exponent s | a.degree ≤ D} by ext; simp]
  change Nat.card {i : Exponent s // i.degree ≤ D} = _
  rw [Nat.card_congr (paddedMultiset s D), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show s+1+D-1=s+D by omega, Nat.add_comm D s]
  exact Nat.choose_symm_add.symm

def indexFibers {ι : Type*} (S : Finset ι) (J : ι → Finset ℕ) : Finset (ι × ℕ) :=
  (S.sigma J).map (Equiv.sigmaEquivProd ι ℕ).toEmbedding

@[simp] theorem mem_indexFibers {ι : Type*} {S : Finset ι} {J : ι → Finset ℕ} {i : ι} {j : ℕ} :
    (i,j) ∈ indexFibers S J ↔ i ∈ S ∧ j ∈ J i := by
  change _ ∈ Finset.map _ _ ↔ _
  rw [Finset.mem_map_equiv]
  exact Finset.mem_sigma

theorem card_indexFibers {ι : Type*} (S : Finset ι) (J : ι → Finset ℕ) :
    (indexFibers S J).card = ∑ i ∈ S, (J i).card := by rw [indexFibers, card_map, card_sigma]

private def simplexFibers (s D : ℕ) :
    ↥(indexFibers (boundedExponents s D) (fun i => range (D+1-i.degree))) ≃ ↥(boundedExponents (s+1) D) where
  toFun z := ⟨Finsupp.cons z.val.2 z.val.1,by
    obtain ⟨h,k⟩ := mem_indexFibers.mp z.property
    rw [mem_boundedExponents, degree_cons]
    have hj : z.val.2 < D+1-z.val.1.degree := Finset.mem_range.mp k
    have hi : z.val.1.degree ≤ D := mem_boundedExponents.mp h
    change z.val.2 + z.val.1.degree ≤ D
    omega⟩
  invFun m := ⟨(m.val.tail,m.val 0),by
    have h := degree_cons (m.val 0) m.val.tail
    rw [Finsupp.cons_tail] at h
    have dm := mem_boundedExponents.mp m.property
    exact mem_indexFibers.mpr ⟨mem_boundedExponents.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  left_inv z := Subtype.ext (by simp)
  right_inv m := Subtype.ext (Finsupp.cons_tail ..)

theorem sum_simplex_fibers (s D : ℕ) :
    ∑ i ∈ boundedExponents s D, (D+1-i.degree) = (D+s+1).choose (s+1) := by
  have h := Fintype.card_congr (simplexFibers s D)
  simpa [card_indexFibers, card_boundedExponents, Nat.add_assoc] using h

theorem degree_sum_identity (s D : ℕ) :
    (∑ i ∈ boundedExponents s D, i.degree) + (D+s+1).choose (s+1) = (D+1)*(D+s).choose s := by
  rw [← sum_simplex_fibers, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ boundedExponents s D, (D+1) := Finset.sum_congr rfl fun i hi => by
      have := mem_boundedExponents.mp hi
      omega
    _ = _ := by simp [card_boundedExponents, Nat.mul_comm]

/-- The horizontal and distinguished-coordinate exponents of the test space. -/
def testIndices (s q r : ℕ) : Finset (Exponent s × ℕ) :=
  indexFibers (boundedExponents s (r*q-1)) fun i => range ((2*q-1)*r-i.degree)

/-- The high constraints in equations (5) and (6), at integral thresholds r and R. -/
def highIndices (s q r R : ℕ) : Finset (Exponent s × ℕ) :=
  indexFibers (boundedExponents s (r-1)) fun i => Finset.Ico (R-i.degree) (R-i.degree/q)

theorem mem_testIndices {s q r : ℕ} (hq : 0<q) (hr : 0<r) {i : Exponent s} {j : ℕ} :
    (i,j) ∈ testIndices s q r ↔ i.degree < r*q ∧ i.degree+j < (2*q-1)*r := by
  simp only [testIndices,mem_indexFibers,mem_boundedExponents,mem_range]
  have := Nat.mul_pos hr hq
  omega

theorem mem_highIndices {s q r R : ℕ} (hr : 0<r) (hR : r≤R) {i : Exponent s} {j : ℕ} :
    (i,j) ∈ highIndices s q r R ↔ i.degree<r ∧ j < R-i.degree/q ∧ R ≤ i.degree+j := by
  simp only [highIndices, mem_indexFibers,mem_boundedExponents, Finset.mem_Ico]
  omega

theorem high_fibers (s q r R : ℕ) (hR : r≤R) (hr : 0<r) :
    (highIndices s q r R).card = ∑ i ∈ boundedExponents s (r-1), (i.degree-i.degree/q) := by
  rw [highIndices, card_indexFibers]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.card_Ico]
  have := mem_boundedExponents.mp hi
  have := Nat.div_le_self i.degree q
  omega

/-- The exact monomial count in equation (8). -/
theorem card_testIndices (s q r : ℕ) (hq : 1≤q) (hr : 0<r) :
    (testIndices s q r).card = (q-1)*r*(r*q+s-1).choose s + (r*q+s).choose (s+1) := by
  let D := r*q-1
  have a := Nat.mul_pos hr hq
  have hd : D+1=r*q := by dsimp [D]; omega
  have split : (2*q-1)*r = (q-1)*r + r*q := by
    rw [show 2*q-1=(q-1)+q by omega, Nat.add_mul, Nat.mul_comm q r]
  rw [testIndices, card_indexFibers]
  calc
    _ = ∑ i ∈ boundedExponents s D, ((q-1)*r+(D+1-i.degree)) := Finset.sum_congr rfl fun i hi => by
      rw [card_range,split,← hd]
      have := mem_boundedExponents.mp hi
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_simplex_fibers, show D+s+1=r*q+s by omega]
      simp [card_boundedExponents, show D+s=r*q+s-1 by omega, Nat.mul_comm]

end
end Kakeya
