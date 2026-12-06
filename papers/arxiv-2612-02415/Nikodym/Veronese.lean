import Nikodym.AffineHilbertPolynomial

/-! The affine Veronese presentation and its exact effect on the degree filtration. -/

namespace Nikodym
noncomputable section
open MvPolynomial
open scoped Classical

variable {E : Type*} [Field E] {d : ℕ}

def VeroneseExponents (d D : ℕ) := {a : Fin d →₀ ℕ // a.degree ≤ D}

instance (d D : ℕ) : Finite (VeroneseExponents d D) :=
  Finsupp.finite_of_degree_le (σ := Fin d) D

def veroneseDimension (d D : ℕ) := Nat.card (VeroneseExponents d D)

def veroneseEnumeration (d D : ℕ) : VeroneseExponents d D ≃ Fin (veroneseDimension d D) :=
  Finite.equivFin _

def veroneseMap (E : Type*) [Field E] (d D : ℕ) :
    GridPolynomial E (veroneseDimension d D) →ₐ[E] GridPolynomial E d :=
  aeval fun i => monomial ((veroneseEnumeration d D).symm i).val 1

theorem veronese_degree (D : ℕ) (f : GridPolynomial E (veroneseDimension d D)) :
    (veroneseMap E d D f).totalDegree ≤ f.totalDegree * D := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
  apply (totalDegree_mul ..).trans
  simp only [veroneseMap, aeval_C, algebraMap_eq, totalDegree_C, zero_add]
  apply (totalDegree_finset_prod ..).trans
  apply le_trans (b := (∑ i, m i)*D)
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [map_pow, aeval_X]
    apply (totalDegree_pow ..).trans
    apply Nat.mul_le_mul_left
    simpa only [totalDegree_monomial _ one_ne_zero] using ((veroneseEnumeration d D).symm i).property
  · apply Nat.mul_le_mul_right
    simpa only [← Finsupp.sum_fintype m (fun _ s => s) (fun _ => rfl)] using le_totalDegree hm

private theorem veronese_monomial_preimage (D k : ℕ) (a : Fin d →₀ ℕ) (ha : a.degree ≤ k*D) :
    ∃ g : GridPolynomial E (veroneseDimension d D), g.totalDegree ≤ k ∧
      veroneseMap E d D g = monomial a 1 := by
  induction k generalizing a with
  | zero =>
    have h : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by simpa using ha)
    exact ⟨1, by simp, by simp [h]⟩
  | succ k ih =>
    obtain ⟨b, hba, hb⟩ := Finsupp.exists_le_degree_eq a (min a.degree D) (min_le_left ..)
    have hd := congrArg Finsupp.degree (tsub_add_cancel_of_le hba)
    rw [map_add, hb] at hd
    have ha' : (a-b).degree ≤ k*D := by rw [Nat.succ_mul] at ha; omega
    obtain ⟨g, dg, eg⟩ := ih (a-b) ha'
    let j := veroneseEnumeration d D ⟨b, hb.trans_le (min_le_right ..)⟩
    refine ⟨g*X j, (totalDegree_mul ..).trans (by simp; omega), ?_⟩
    rw [map_mul, eg]
    simp only [veroneseMap, aeval_X, j, Equiv.symm_apply_apply, monomial_mul, one_mul,
      tsub_add_cancel_of_le hba]

theorem veronese_bounded_preimage (D k : ℕ) (f : GridPolynomial E d) (hf : f.totalDegree ≤ k*D) :
    ∃ g : GridPolynomial E (veroneseDimension d D), g.totalDegree ≤ k ∧ veroneseMap E d D g = f := by
  choose g dg hg using fun m (hm : m ∈ f.support) =>
    veronese_monomial_preimage (E := E) D k m ((le_totalDegree hm).trans hf)
  refine ⟨∑ m : f.support, C (coeff m f) * g m.val m.property, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m _
    exact (totalDegree_mul ..).trans (by simpa using dg m.val m.property)
  · have hC (c : E) : veroneseMap E d D (C c) = C c := aeval_C _ _
    simp only [map_sum, map_mul, hC, hg, C_mul_monomial, mul_one]
    exact (Finset.sum_coe_sort f.support (fun v => monomial v (coeff v f))).trans f.as_sum.symm

def veronesePresentation (I : Ideal (GridPolynomial E d)) (D : ℕ) :=
  (Ideal.Quotient.mkₐ E I).comp (veroneseMap E d D)

def veroneseIdeal (I : Ideal (GridPolynomial E d)) (D : ℕ) :
    Ideal (GridPolynomial E (veroneseDimension d D)) :=
  RingHom.ker (veronesePresentation I D)

theorem veronese_surjective (I : Ideal (GridPolynomial E d)) (D : ℕ) (hD : 0 < D) :
    Function.Surjective (veronesePresentation I D) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g, _, hg⟩ := veronese_bounded_preimage D f.totalDegree f
    (by simpa using Nat.mul_le_mul_left f.totalDegree hD)
  exact ⟨g, congrArg (Ideal.Quotient.mk I) hg⟩

theorem veronese_hilbert (I : Ideal (GridPolynomial E d)) (D : ℕ) (hD : 0 < D) (k : ℕ) :
    hilbertFunctionNat (veroneseIdeal I D) k = hilbertFunctionNat I (k*D) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (veronese_surjective I D hD)
  have he : (boundedClasses (veroneseIdeal I D) k).map e.toLinearEquiv.toLinearMap = boundedClasses I (k*D) := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, dg, rfl⟩, rfl⟩
      refine ⟨veroneseMap E d D g, (mem_restrictTotalDegree ..).mpr ?_, rfl⟩
      exact (veronese_degree _ _).trans (Nat.mul_le_mul_right _ ((mem_restrictTotalDegree ..).mp dg))
    · rintro ⟨f, df, rfl⟩
      obtain ⟨g, dg, eg⟩ := veronese_bounded_preimage D k f ((mem_restrictTotalDegree ..).mp df)
      refine ⟨Ideal.Quotient.mk _ g, ⟨g, (mem_restrictTotalDegree ..).mpr dg, rfl⟩, ?_⟩
      exact congrArg (Ideal.Quotient.mk I) eg
  unfold hilbertFunctionNat
  rw [← he]
  exact (e.toLinearEquiv.submoduleMap _).finrank_eq

theorem veronese_hilbert_polynomial (I : Ideal (GridPolynomial E d)) (D : ℕ) (hD : 0 < D) :
    affineHilbertPolynomial (veroneseIdeal I D) =
      (affineHilbertPolynomial I).comp (Polynomial.C (D : ℚ) * Polynomial.X) := by
  symm
  apply affineHilbertPolynomial_unique
  obtain ⟨N, hN⟩ := affineHilbertPolynomial_eventual I
  refine ⟨N, fun k hk => ?_⟩
  rw [veronese_hilbert I D hD, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_comm, ← Nat.cast_mul, hN]
  exact hk.trans (by simpa using Nat.mul_le_mul_left k hD)

theorem veronese_multiplicity (I : Ideal (GridPolynomial E d)) (D : ℕ) (hD : 0 < D) :
    affineMultiplicity (veroneseIdeal I D) = affineMultiplicity I * D ^ (affineHilbertPolynomial I).natDegree := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have deg : (Polynomial.C (D : ℚ)*Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hd
  unfold affineMultiplicity
  rw [veronese_hilbert_polynomial _ _ hD, Polynomial.natDegree_comp, deg, mul_one,
    Polynomial.leadingCoeff_comp (by omega), Polynomial.leadingCoeff_mul]
  simp only [Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one, mul_assoc]

end
end Nikodym
