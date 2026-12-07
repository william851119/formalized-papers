import ConvexHoles.ExactSequences
import AlmostNets.PolySpace
import Mathlib.Data.Nat.Bitwise

namespace ConvexHoles
open Polynomial Finset
open scoped Classical
noncomputable section

/-- Read the binary digits of the nonnegative index as polynomial
coefficients, starting with its least significant digit. -/
def indexPolynomial (n : ℕ) : (ZMod 2)[X] :=
  ((degreeLTEquiv (ZMod 2) (n+1)).symm
    (fun i => if n.testBit i.val then 1 else 0) : degreeLT (ZMod 2) (n+1))

@[simp] theorem indexPolynomial_coeff (n j : ℕ) :
    (indexPolynomial n).coeff j = if n.testBit j then 1 else 0 := by
  by_cases hj : j<n+1
  · exact congrFun ((degreeLTEquiv (ZMod 2) (n+1)).apply_symm_apply _) ⟨j,hj⟩
  · have bound : n < 2^j := (show n<j by omega).trans Nat.lt_two_pow_self
    rw [Nat.testBit_lt_two_pow bound, if_neg (by decide : ¬ false=true)]
    apply coeff_eq_zero_of_degree_lt
    have h := ((degreeLTEquiv (ZMod 2) (n+1)).symm
      (fun i => if n.testBit i.val then 1 else 0)).property
    exact (mem_degreeLT.mp h).trans_le (by exact_mod_cast (show n+1≤j by omega))

theorem indexPolynomial_injective : Function.Injective indexPolynomial := by
  intro n p h
  apply Nat.eq_of_testBit_eq
  intro j
  have eq := congrArg (fun f : (ZMod 2)[X] => f.coeff j) h
  simp only [indexPolynomial_coeff] at eq
  cases a : n.testBit j <;> cases b : p.testBit j <;> simp_all

private theorem block_quot {a m n : ℕ} (hn : n∈digitBlock a m) :
    n/2^m = a := by
  obtain ⟨low,high⟩ := mem_Ico.mp hn
  have pos : 0<2^m := by positivity
  have h0 := (Nat.le_div_iff_mul_le pos).mpr low
  have h1 := (Nat.div_lt_iff_lt_mul pos).mpr high
  omega

theorem block_diff_degree {a m n : ℕ} (hn : n∈digitBlock a m) :
    (indexPolynomial n-indexPolynomial (a*2^m)).degree < m := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_sub,sub_eq_zero,indexPolynomial_coeff,indexPolynomial_coeff]
  have lo : m≤j := by exact_mod_cast hj
  have eq : n.testBit j=(a*2^m).testBit j := by
    have h : (a*2^m)/2^m=a := Nat.mul_div_cancel _ (by positivity)
    have hn' := block_quot hn
    have := congrArg (fun l : ℕ => l.testBit (j-m)) (hn'.trans h.symm)
    simpa only [Nat.testBit_div_two_pow,Nat.sub_add_cancel lo] using this
  rw [eq]

/-- Every aligned index block supplies every low polynomial once, translated
by the fixed high coefficient polynomial for that block. -/
def blockPolynomial (a m : ℕ) : ↥(digitBlock a m) ≃ ↥(AlmostNets.boundedPolys 2 m) := by
  apply Equiv.ofBijective (fun n => ⟨indexPolynomial n-indexPolynomial (a*2^m),
    AlmostNets.mem_boundedPolys.mpr (block_diff_degree n.property)⟩)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro n j eq
    apply Subtype.ext
    apply indexPolynomial_injective
    have hh : indexPolynomial n-indexPolynomial (a*2^m) = indexPolynomial j-indexPolynomial (a*2^m) :=
      congrArg (fun g : ↥(AlmostNets.boundedPolys 2 m) => g.val) eq
    simpa only [sub_add_cancel] using congrArg (fun f : (ZMod 2)[X] => f+indexPolynomial (a*2^m)) hh
  · simp [AlmostNets.boundedPolys_card]

@[simp] theorem blockPolynomial_shift (a m : ℕ) (n : ↥(digitBlock a m)) :
    indexPolynomial (a*2^m)+(blockPolynomial a m n : (ZMod 2)[X])=indexPolynomial n := by
  change indexPolynomial (a*2^m)+(indexPolynomial n-indexPolynomial (a*2^m))=_
  abel

end
end ConvexHoles
