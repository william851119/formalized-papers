import Nikodym.Hilbert
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! Standard monomials for the degree filtration of an affine coordinate ring (§2.4). -/

open MvPolynomial MonomialOrder
open scoped Classical MonomialOrder
namespace Nikodym

variable {E : Type*} [Field E] {d : ℕ}

/-- The degree-lex standard monomials. A forbidden exponent is divisible by
the leading exponent of a nonzero element of the ideal. -/
def IsStandard (I : Ideal (GridPolynomial E d)) (a : Fin d →₀ ℕ) : Prop :=
  ∀ f ∈ I, f ≠ 0 → ¬degLex.degree f ≤ a

theorem standard_of_le {I : Ideal (GridPolynomial E d)} {a b : Fin d →₀ ℕ}
    (h : a ≤ b) (hb : IsStandard I b) : IsStandard I a :=
  fun f hf hn hab => hb f hf hn (hab.trans h)

def standardThrough (I : Ideal (GridPolynomial E d)) (D : ℕ) : Set (Fin d →₀ ℕ) :=
  {a | IsStandard I a ∧ a.degree ≤ D}

theorem standardThrough_finite (I : Ideal (GridPolynomial E d)) (D : ℕ) :
    (standardThrough I D).Finite :=
  (Finsupp.finite_of_degree_le D).subset fun _ h => h.2

private theorem remainder_exists (I : Ideal (GridPolynomial E d)) (D : ℕ)
    (f : GridPolynomial E d) (hf : f ∈ restrictTotalDegree (Fin d) E D) :
    ∃ r ∈ restrictSupport E (standardThrough I D), Ideal.Quotient.mk I r = Ideal.Quotient.mk I f := by
  let B := {b : GridPolynomial E d | b ∈ I ∧ b ≠ 0}
  have units (b : GridPolynomial E d) (hb : b ∈ B) : IsUnit (degLex.leadingCoeff b) :=
    isUnit_iff_ne_zero.mpr (fun h => hb.2 (degLex.leadingCoeff_eq_zero_iff.mp h))
  obtain ⟨g,r,eqv,divdeg,std⟩ := degLex.div_set units f
  let term := Finsupp.linearCombination (GridPolynomial E d) (fun b : B => b.val) g
  have term_mem : term ∈ I := by
    change (∑ b ∈ g.support, g b * b.val) ∈ I
    exact I.sum_mem fun b _ => I.mul_mem_left _ b.property.1
  have term_deg : term ∈ restrictTotalDegree (Fin d) E D := by
    change (∑ b ∈ g.support, g b * b.val) ∈ _
    apply Submodule.sum_mem
    intro b _
    rw [mem_restrictTotalDegree, mul_comm]
    exact (degLex_totalDegree_monotone (divdeg b)).trans ((mem_restrictTotalDegree ..).mp hf)
  have repr : f = term + r := eqv
  have rdeg : r ∈ restrictTotalDegree (Fin d) E D := by
    rw [← add_sub_cancel_left term r, ← repr]
    exact Submodule.sub_mem _ hf term_deg
  refine ⟨r, ?_, ?_⟩
  · apply (mem_restrictSupport_iff E).mpr
    intro a ha
    exact ⟨fun b hb hn => std a ha b ⟨hb,hn⟩, (mem_restrictSupport_iff E).mp rdeg ha⟩
  · rw [repr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr term_mem, zero_add]

/-- Counting standard monomials through D gives the dimension of the actual
image of degree-bounded polynomials in the quotient by I. -/
theorem hilbertFunctionNat_eq_standard (I : Ideal (GridPolynomial E d)) (D : ℕ) :
    hilbertFunctionNat I D = (standardThrough I D).ncard := by
  classical
  let S := restrictSupport E (standardThrough I D)
  let q := (Ideal.Quotient.mkₐ E I).toLinearMap
  let t := q.comp S.subtype
  have inj : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p eqv
    have pm : p.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp eqv
    by_contra ne
    have hn : p.val ≠ 0 := fun h => ne (Subtype.ext h)
    have hp := ((mem_restrictSupport_iff E).mp p.property) (degLex.degree_mem_support hn)
    exact hp.1 p.val pm hn le_rfl
  have eqr : LinearMap.range t = boundedClasses I D := by
    apply le_antisymm
    · rintro y ⟨p,rfl⟩
      refine ⟨p.val,?_,rfl⟩
      exact (mem_restrictSupport_iff E).mpr fun a ha => (((mem_restrictSupport_iff E).mp p.property) ha).2
    · rintro y ⟨p,hp,rfl⟩
      obtain ⟨r,hr,e⟩ := remainder_exists I D p hp
      exact ⟨⟨r,hr⟩,e⟩
  letI := (standardThrough_finite I D).fintype
  rw [hilbertFunctionNat, ← eqr, LinearMap.finrank_range_of_inj inj,
    Module.finrank_eq_card_basis (basisRestrictSupport E (standardThrough I D))]
  simp [Set.ncard_eq_toFinset_card']

end Nikodym
