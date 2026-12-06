import Nikodym.StandardCoordinates
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Dimension of a hypersurface in the polynomial algebra used in Noether normalization. -/

namespace Nikodym

open MvPolynomial MonomialOrder
open scoped MonomialOrder

theorem principal_of_height_one {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] (Q : Ideal R) [hQ : Q.IsPrime] (nonzero : Q ≠ ⊥)
    (ht : Q.height ≤ 1) : ∃ g : R, Prime g ∧ Q = Ideal.span {g} := by
  obtain ⟨g,mem,prime⟩ := hQ.exists_mem_prime_of_ne_bot nonzero
  let J := Ideal.span ({g} : Set R)
  haveI : J.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have proper : J ≠ ⊥ := fun eq ↦ prime.ne_zero
    (show g ∈ (⊥ : Ideal R) from eq ▸ (Ideal.subset_span (Set.mem_singleton g) : g ∈ J))
  have incl : J ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)
  refine ⟨g,prime,le_antisymm ?_ incl⟩
  by_contra wrong
  have low := Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr proper)
  have high := Ideal.primeHeight_add_one_le_of_lt (lt_of_le_not_ge incl wrong)
  rw [← Ideal.height_eq_primeHeight,Ideal.height_bot,zero_add,← Ideal.height_eq_primeHeight] at low
  rw [← Ideal.height_eq_primeHeight,← Ideal.height_eq_primeHeight] at high
  have bad : (2:ℕ∞) ≤ 1 := (add_le_add low (le_refl 1)).trans (high.trans ht)
  exact (by decide : ¬ (2:ℕ∞) ≤ 1) bad

theorem polynomial_quotient_trdeg_lt {E : Type*} [Field E] {s : ℕ}
    (I : Ideal (GridPolynomial E s)) [I.IsPrime] (nz : I ≠ ⊥) :
    Algebra.trdeg E (GridPolynomial E s ⧸ I) < (s : Cardinal) := by
  classical
  by_contra! le
  obtain ⟨j,ind⟩ := exists_independent_coordinates I s le
  have inj : Function.Injective j := fun a b eq ↦ ind.injective (congrArg (fun i ↦ Ideal.Quotient.mk I (X i)) eq)
  let e := Equiv.ofBijective j ⟨inj,Finite.surjective_of_injective inj⟩
  let π := Ideal.Quotient.mkₐ E I
  have full : AlgebraicIndependent E (fun i : Fin s ↦ π (X i)) := by
    convert ind.comp e.symm e.symm.injective using 1
    funext i
    change π (X i) = π (X (e (e.symm i)))
    rw [e.apply_symm_apply]
  have ident : aeval (fun i : Fin s ↦ π (X i)) = π := by ext i; simp
  have hinj := algebraicIndependent_iff_injective_aeval.mp full
  rw [ident] at hinj
  apply nz
  exact (Ideal.Quotient.mk_bijective_iff_eq_bot I).mp ⟨hinj,Ideal.Quotient.mk_surjective⟩

theorem polynomial_hypersurface_dimension {E : Type*} [Field E] {s : ℕ}
    (g : GridPolynomial E s) (prime : Prime g) :
    Algebra.trdeg E (GridPolynomial E s ⧸ Ideal.span {g}) + 1 = (s : Cardinal) := by
  classical
  let J := Ideal.span ({g} : Set (GridPolynomial E s))
  haveI : J.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  have nz : J ≠ ⊥ := fun eq ↦ prime.ne_zero
    (show g ∈ (⊥ : Ideal (GridPolynomial E s)) from eq ▸ (Ideal.subset_span (Set.mem_singleton g) : g ∈ J))
  have nonconstant : degLex.degree g ≠ 0 := by
    intro eq
    have C := degLex.eq_C_of_degree_eq_zero eq
    apply prime.not_unit
    apply (congrArg IsUnit C).mpr
    exact IsUnit.map (MvPolynomial.C (σ := Fin s)) ((degLex.leadingCoeff_ne_zero_iff.mpr prime.ne_zero).isUnit)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (DFunLike.coe_injective.ne nonconstant)
  have ni : degLex.degree g i ≠ 0 := hi
  let S := Finset.univ.erase i
  have std (a : Fin s →₀ ℕ) (ha : a.support ⊆ S) : IsStandard J a := by
    intro f hf fn hle
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hf
    have h := hle i
    rw [degLex.degree_mul prime.ne_zero (right_ne_zero_of_mul fn), Finsupp.add_apply] at h
    have ai : a i = 0 := Finsupp.notMem_support_iff.mp (fun mem ↦ (Finset.notMem_erase i _) (ha mem))
    omega
  have lower := (independent_of_standard_coordinates J S std).lift_cardinalMk_le_trdeg
  have lc : S.card = s-1 := by simp [S]
  rw [Cardinal.mk_fintype,Fintype.card_coe,lc] at lower
  have lo : ((s-1:ℕ):Cardinal) ≤ Algebra.trdeg E (GridPolynomial E s ⧸ J) := by simpa using lower
  have up := polynomial_quotient_trdeg_lt J nz
  let r := (Algebra.trdeg E (GridPolynomial E s ⧸ J)).toNat
  have rd : (r:Cardinal) = Algebra.trdeg E (GridPolynomial E s ⧸ J) :=
    Cardinal.cast_toNat_of_lt_aleph0 (up.trans Cardinal.natCast_lt_aleph0)
  change Algebra.trdeg E (GridPolynomial E s ⧸ J) + 1 = _
  rw [← rd] at lo up ⊢
  have l : s-1 ≤ r := by exact_mod_cast lo
  have u : r < s := by exact_mod_cast up
  exact_mod_cast (show r+1=s by omega)

end Nikodym
