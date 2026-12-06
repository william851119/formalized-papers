import Nikodym.PrincipalDimension
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The minimal primes of a proper principal section of an affine domain all
have transcendence degree one less than the original domain. -/

namespace Nikodym

universe u
variable {E A : Type u} [Field E] [CommRing A] [IsDomain A] [Algebra E A]
    [Algebra.FiniteType E A]

private theorem integral_trdeg {B S : Type u} [CommRing B] [IsDomain B] [CommRing S] [IsDomain S]
    [Algebra E B] [Algebra B S] [Algebra E S] [IsScalarTower E B S]
    [Algebra.IsIntegral B S] [FaithfulSMul B S] : Algebra.trdeg E S = Algebra.trdeg E B := by
  obtain ⟨v,h⟩ := exists_isTranscendenceBasis E B
  exact (h.algebraMap_comp (A := S)).cardinalMk_eq_trdeg.symm.trans h.cardinalMk_eq_trdeg

private theorem normalize_prime (P : Ideal A) [P.IsPrime] (nz : P ≠ ⊥) :
    ∃ (s : ℕ) (Q : Ideal (GridPolynomial E s)), Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.height ≤ P.height ∧
      Algebra.trdeg E (A ⧸ P) = Algebra.trdeg E (GridPolynomial E s ⧸ Q) ∧ Algebra.trdeg E A = s := by
  classical
  obtain ⟨s,g,ginj,gint⟩ := exists_integral_inj_algHom_of_fg E A
  let B := GridPolynomial E s
  letI : Algebra B A := g.toRingHom.toAlgebra
  haveI : IsScalarTower E B A := .of_algebraMap_eq (fun x ↦ (g.commutes x).symm)
  haveI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr ginj
  haveI : Algebra.IsIntegral B A := ⟨gint⟩
  haveI : IsIntegrallyClosed B := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin s) E))
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E A
  let Q := P.under B
  haveI : Q.IsPrime := Ideal.comap_isPrime (algebraMap B A) P
  have nzQ : Q ≠ ⊥ := fun eq ↦ nz (Ideal.eq_bot_of_comap_eq_bot eq)
  have heightQ : Q.height ≤ P.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown Q P]
    exact le_self_add
  haveI : FaithfulSMul (B ⧸ Q) (A ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.algebraMap_quotient_injective
  refine ⟨s,Q,inferInstance,nzQ,heightQ,integral_trdeg (B := B ⧸ Q),?_⟩
  rw [integral_trdeg (B := B) (S := A)]
  simp [B,GridPolynomial]

theorem trdeg_nonzero_quotient_lt (P : Ideal A) [P.IsPrime] (nz : P ≠ ⊥) :
    Algebra.trdeg E (A ⧸ P) < Algebra.trdeg E A := by
  obtain ⟨s,Q,hQ,qn,_,left,right⟩ := normalize_prime (E := E) P nz
  rw [left,right]
  exact polynomial_quotient_trdeg_lt Q qn

theorem trdeg_height_one (P : Ideal A) [P.IsPrime] (nz : P ≠ ⊥) (ht : P.height ≤ 1) :
    Algebra.trdeg E (A ⧸ P) + 1 = Algebra.trdeg E A := by
  obtain ⟨s,Q,hQ,qn,le,left,right⟩ := normalize_prime (E := E) P nz
  obtain ⟨b,hb,eq⟩ := principal_of_height_one Q qn (le.trans ht)
  rw [left,right,eq]
  exact polynomial_hypersurface_dimension b hb

theorem trdeg_prime_lt_of_lt {d : ℕ} (I P : Ideal (GridPolynomial E d)) [I.IsPrime] [P.IsPrime]
    (lt : I < P) : Algebra.trdeg E (GridPolynomial E d ⧸ P) < Algebra.trdeg E (GridPolynomial E d ⧸ I) := by
  let M := P.map (Ideal.Quotient.mk I)
  haveI : M.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (I.mk_ker.trans_le lt.le)
  have nz : M ≠ ⊥ := by
    obtain ⟨f,hp,hi⟩ := SetLike.exists_of_lt lt
    intro H
    have fm : Ideal.Quotient.mk I f ∈ M := Ideal.mem_map_of_mem _ hp
    exact hi (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I f ∈ (⊥ : Ideal _) from H ▸ fm))
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ E lt.le).trdeg_eq]
  exact trdeg_nonzero_quotient_lt M nz

/-- Application of Krull's principal ideal theorem to each component of V∩Z(f). -/
theorem cut_component_dimension {d : ℕ} (I P : Ideal (GridPolynomial E d)) [I.IsPrime]
    (f : GridPolynomial E d) (hf : f ∉ I) (hp : P ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    Algebra.trdeg E (GridPolynomial E d ⧸ P) + 1 = Algebra.trdeg E (GridPolynomial E d ⧸ I) := by
  let M := P.map (Ideal.Quotient.mk I)
  have incl : I ≤ P := le_sup_left.trans hp.1.2
  haveI : P.IsPrime := hp.1.1
  haveI : M.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (I.mk_ker.trans_le incl)
  have nz : M ≠ ⊥ := by
    intro H
    have fp : f ∈ P := (le_sup_right.trans hp.1.2) (Ideal.subset_span (Set.mem_singleton f))
    have fm : Ideal.Quotient.mk I f ∈ M := Ideal.mem_map_of_mem _ fp
    exact hf (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I f ∈ (⊥ : Ideal _) from H ▸ fm))
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ E incl).trdeg_eq]
  exact trdeg_height_one M nz (Ideal.map_height_le_one_of_mem_minimalPrimes hp)

end Nikodym
