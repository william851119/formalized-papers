import Nikodym.AffinePointHeight

/-! A principal section through a rational point has a component of dimension at least r. -/
namespace Nikodym
open MvPolynomial
noncomputable section
variable {E : Type*} [Field E]

private theorem krull_le_of_integral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] : ringKrullDim B ≤ ringKrullDim A := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
  intro P Q h
  have lt : P.asIdeal < Q.asIdeal := h
  obtain ⟨le,x,hx,nx⟩ := SetLike.lt_iff_le_and_exists.mp lt
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff le ⟨hx,nx⟩ (Algebra.IsIntegral.isIntegral x)

private theorem normalized_component {B : Type*} [CommRing B] [Nontrivial B] [Algebra E B]
    [Algebra.FiniteType E B] (r : ℕ) (hr : (r : WithBot ℕ∞) ≤ ringKrullDim B) :
    ∃ Q : Ideal B, Q.IsPrime ∧ (r : Cardinal) ≤ Algebra.trdeg E (B ⧸ Q) := by
  obtain ⟨s,g,inj,int⟩ := exists_integral_inj_algHom_of_fg E B
  let P := GridPolynomial E s
  letI : Algebra P B := g.toRingHom.toAlgebra
  haveI : IsScalarTower E P B := .of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : Algebra.IsIntegral P B := ⟨int⟩
  have rs : r ≤ s := by
    have dim := hr.trans (krull_le_of_integral (A := P) (B := B))
    change _ ≤ ringKrullDim (MvPolynomial (Fin s) E) at dim
    simpa using dim
  have bot : (⊥ : Ideal B).comap (algebraMap P B) ≤ ⊥ := by
    rw [← RingHom.ker_eq_comap_bot]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp inj).le
  obtain ⟨Q,_,hq,comap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal P) (⊥ : Ideal B) bot
  let γ := (Ideal.Quotient.mkₐ E Q).comp g
  have hg : Function.Injective γ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hb : a ∈ Q.comap (algebraMap P B) := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mp ha
    exact Ideal.mem_bot.mp (comap ▸ hb)
  have ai := (algebraicIndependent_X (Fin s) E).map (f := γ) hg.injOn
  have bound : (s : Cardinal) ≤ Algebra.trdeg E (B ⧸ Q) := by
    simpa using ai.lift_cardinalMk_le_trdeg
  exact ⟨Q,hq,(by exact_mod_cast rs : (r:Cardinal)≤s).trans bound⟩

theorem principal_section_component {A : Type*} [CommRing A] [IsDomain A] [Algebra E A]
    [Algebra.FiniteType E A] (z : A →ₐ[E] E) (f : A) (hf : z f = 0) {r : ℕ}
    (dim : ((r+1 : ℕ) : Cardinal) ≤ Algebra.trdeg E A) :
    ∃ Q : Ideal A, Q.IsPrime ∧ f ∈ Q ∧ (r : Cardinal) ≤ Algebra.trdeg E (A ⧸ Q) := by
  let J := Ideal.span {f}
  let B := A ⧸ J
  let M := RingHom.ker z.toRingHom
  haveI : M.IsPrime := RingHom.ker_isPrime _
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E A
  have hJ : J ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  haveI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (fun eq => (show M.IsPrime from inferInstance).ne_top (top_le_iff.mp (eq ▸ hJ)))
  have ht := affine_point_height_ge z dim
  have hp := Ideal.height_le_ringKrullDim_quotient_add_one (p := M) (r := f) hf
  have hb : (r : WithBot ℕ∞) ≤ ringKrullDim B := by
    have he : ((r:WithBot ℕ∞)+1) ≤ ringKrullDim B + 1 := by
      exact (by exact_mod_cast ht : ((r:WithBot ℕ∞)+1) ≤ (M.height:WithBot ℕ∞)).trans hp
    exact (WithBot.add_le_add_iff_right' (c := (1 : WithBot ℕ∞)) (by simp)
      (WithBot.coe_eq_coe.not.mpr (by simp : (1 : ℕ∞) ≠ ⊤))).mp he
  obtain ⟨Q,hQ,htr⟩ := normalized_component (E := E) r hb
  let P := Q.comap (Ideal.Quotient.mk J)
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  refine ⟨P,inferInstance,?_,?_⟩
  · change Ideal.Quotient.mk J f ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))]
    exact Q.zero_mem
  · let φ := (Ideal.Quotient.mkₐ E Q).comp (Ideal.Quotient.mkₐ E J)
    have surj : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := φ) surj
    have hP : P = RingHom.ker φ.toRingHom := by
      ext a
      change Ideal.Quotient.mk J a ∈ Q ↔ Ideal.Quotient.mk Q (Ideal.Quotient.mk J a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.symm
    rw [hP]
    exact htr.trans_eq e.trdeg_eq.symm

end
end Nikodym
