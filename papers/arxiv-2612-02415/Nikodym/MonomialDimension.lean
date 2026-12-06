import Nikodym.Hilbert
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight

/-! The monomial count for bounded-degree polynomials in §§2.2 and 2.4. -/

open MvPolynomial
open scoped Classical
namespace Nikodym

private abbrev ExactExps (d D : ℕ) := {a : Fin d →₀ ℕ // a.degree = D}
private abbrev BoundExps (d D : ℕ) := {a : Fin d →₀ ℕ // a.degree ≤ D}

private theorem degree_cons {d : ℕ} (k : ℕ) (a : Fin d →₀ ℕ) :
    (Finsupp.cons k a).degree = k+a.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ]

private noncomputable def padEquiv (d D : ℕ) : BoundExps d D ≃ ExactExps (d+1) D where
  toFun a := ⟨Finsupp.cons (D-a.val.degree) a.val, (degree_cons ..).trans (Nat.sub_add_cancel a.property)⟩
  invFun b := ⟨b.val.tail,by
    have h := degree_cons (b.val 0) b.val.tail
    rw [Finsupp.cons_tail, b.property] at h
    omega⟩
  left_inv a := Subtype.ext (Finsupp.tail_cons ..)
  right_inv b := by
    apply Subtype.ext
    have h := degree_cons (b.val 0) b.val.tail
    rw [Finsupp.cons_tail, b.property] at h
    change Finsupp.cons (D-b.val.tail.degree) b.val.tail = b.val
    rw [show D-b.val.tail.degree=b.val 0 by omega, Finsupp.cons_tail]

private noncomputable def symEquiv (d D : ℕ) : ExactExps d D ≃ Sym (Fin d) D where
  toFun a := ⟨a.val.toMultiset, (Finsupp.card_toMultiset _).trans a.property⟩
  invFun m := ⟨m.val.toFinsupp, (Multiset.toFinsupp_sum_eq _).trans m.property⟩
  left_inv a := Subtype.ext (by simp)
  right_inv m := Subtype.ext (by simp)

/-- The source dimension binom(D+d,d), with D=0 and d=0 included. -/
theorem finrank_degree_bound (E : Type*) [Field E] (d D : ℕ) :
    Module.finrank E (restrictTotalDegree (Fin d) E D) = (D+d).choose d := by
  let S := {a : Fin d →₀ ℕ | a.degree≤D}
  letI := (Finsupp.finite_of_degree_le (σ := Fin d) D).fintype
  change Module.finrank E (restrictSupport E S) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport E S)]
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (BoundExps d D) = _
  rw [Nat.card_congr ((padEquiv d D).trans (symEquiv (d+1) D)), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show d+1+D-1 = d+D by omega, Nat.add_comm D d]
  exact Nat.choose_symm_add.symm

end Nikodym
