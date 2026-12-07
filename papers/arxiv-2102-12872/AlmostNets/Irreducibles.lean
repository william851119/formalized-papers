import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Counting the degree-t minimal polynomials used for the coordinate radices in §2. -/

namespace AlmostNets
open Polynomial Finset IntermediateField
open scoped Classical IntermediateField
noncomputable section
variable (q : ℕ) [Fact q.Prime] (t : ℕ)

private abbrev Ext := GaloisField q t
private abbrev degreeOf (x : Ext q t) := (minpoly (ZMod q) x).natDegree

theorem minpoly_degree_dvd (ht : t≠0) (x : GaloisField q t) : (minpoly (ZMod q) x).natDegree ∣ t := by
  have hx := Algebra.IsIntegral.isIntegral (R := ZMod q) x
  rw [← IntermediateField.adjoin.finrank hx]
  apply dvd_trans _ (dvd_of_eq (GaloisField.finrank q ht))
  exact ⟨_, (Module.finrank_mul_finrank (ZMod q) ((ZMod q)⟮x⟯) (Ext q t)).symm⟩

private theorem frobenius_degree (x : Ext q t) : x^(q^degreeOf q t x)=x := by
  let S := (ZMod q)⟮x⟯
  letI : Fintype S := Fintype.ofFinite S
  let y : S := ⟨x,mem_adjoin_simple_self _ _⟩
  have field_size : Fintype.card S = q ^ degreeOf q t x := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card]
    exact congrArg (q^·) (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod q) x))
  have h := FiniteField.pow_card y
  rw [field_size] at h
  exact congrArg Subtype.val h

private def fixedPoints (i : ℕ) : Finset (Ext q t) :=
  ((X^(q^i)-X : (Ext q t)[X]).roots).toFinset

private theorem card_fixedPoints (i : ℕ) : (fixedPoints q t i).card ≤ q^i := by
  apply (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _ |>.trans _)
  apply le_trans (Polynomial.natDegree_sub_le ..)
  have one : 1≤q^i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fact.out (p := q.Prime)).ne_zero)
  simp [one]

private theorem card_small_degrees (ht : t≠0) [Fintype (Ext q t)] :
    (univ.filter fun x : Ext q t ↦ degreeOf q t x ≠ t).card ≤ q^(t/2+1) := by
  let small := univ.filter fun x : Ext q t ↦ degreeOf q t x ≠ t
  have covered : small ⊆ (range (t/2+1)).biUnion (fixedPoints q t) := by
    intro x mem
    have ne := (mem_filter.mp mem).2
    have pos : 0 < degreeOf q t x := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ZMod q) x)
    obtain ⟨j,hj⟩ := minpoly_degree_dvd q t ht x
    change t=degreeOf q t x*j at hj
    have mult : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp_all
    have small_idx : 2*degreeOf q t x ≤ t := by
      simpa [hj,mul_comm] using Nat.mul_le_mul_left (degreeOf q t x) mult
    apply mem_biUnion.mpr ⟨degreeOf q t x,mem_range.mpr (by omega),?_⟩
    rw [fixedPoints,Multiset.mem_toFinset,Polynomial.mem_roots]
    · simp [Polynomial.IsRoot, frobenius_degree]
    · exact FiniteField.X_pow_card_pow_sub_X_ne_zero _ pos.ne' (Fact.out (p := q.Prime)).one_lt
  have geom (n : ℕ) : ∑ i ∈ range n, q^i ≤ q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      have := Nat.mul_le_mul_left (q^n) (Fact.out (p := q.Prime)).two_le
      omega
  exact (card_le_card covered).trans (card_biUnion_le.trans ((sum_le_sum fun i _ ↦ card_fixedPoints q t i).trans (geom _)))

/-- The degree-t minimal polynomials of all extension-field elements of full degree
are precisely the coordinate polynomials needed in the construction. -/
def coordinatePolynomials : Finset (ZMod q)[X] := by
  letI : Fintype (Ext q t) := Fintype.ofFinite _
  exact (univ.filter fun x : Ext q t ↦ degreeOf q t x = t).image (minpoly (ZMod q))

theorem coordinate_spec (p : (ZMod q)[X]) (hp : p ∈ coordinatePolynomials q t) :
    p.Monic ∧ Irreducible p ∧ p.natDegree=t := by
  obtain ⟨x,h,rfl⟩ := mem_image.mp hp
  have integral := Algebra.IsIntegral.isIntegral (R := ZMod q) x
  exact ⟨minpoly.monic integral,minpoly.irreducible integral,(mem_filter.mp h).2⟩

/-- The displayed lower count, before dividing by t. -/
theorem coordinate_count (ht : t≠0) :
    q^t ≤ t*(coordinatePolynomials q t).card + q^(t/2+1) := by
  letI : Fintype (Ext q t) := Fintype.ofFinite _
  let full := univ.filter fun x : Ext q t ↦ degreeOf q t x = t
  have count : full.card ≤ t*(coordinatePolynomials q t).card := by
    apply card_le_mul_card_image (f:=minpoly (ZMod q))
    intro p hp
    have spec := coordinate_spec q t p hp
    apply le_trans _ (p.ncard_rootSet_le (Ext q t) |>.trans_eq spec.2.2)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro x hx
    have eq := (mem_filter.mp hx).2
    exact (spec.1.mem_rootSet).2 (eq ▸ minpoly.aeval (ZMod q) x)
  have total := Finset.card_filter_add_card_filter_not (s:=univ) (fun x : Ext q t ↦ degreeOf q t x=t)
  rw [card_univ, ← Nat.card_eq_fintype_card,GaloisField.card q t ht] at total
  have rest := card_small_degrees q t ht
  change (univ.filter fun x : Ext q t ↦ degreeOf q t x=t).card ≤ _ at count
  exact total.symm.trans_le (Nat.add_le_add count rest)

end
end AlmostNets
