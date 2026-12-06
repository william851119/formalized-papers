import Nikodym.StandardMonomials
import Nikodym.MonomialDimension
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-! Eventual polynomiality of the actual total-degree filtration via standard monomials. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section

private abbrev Exp (d : ℕ) := Fin d →₀ ℕ

theorem finite_monomial_obstructions {d : ℕ} (S : Set (Fin d →₀ ℕ)) (hS : IsLowerSet S) :
    ∃ G : Finset (Fin d →₀ ℕ), ∀ a, a ∈ S ↔ ∀ b ∈ G, ¬ b ≤ a := by
  letI : WellQuasiOrderedLE (Exp d) := ⟨fun f => wellQuasiOrdered_le (fun n i => f n i)⟩
  let U := {b : Exp d | Minimal (fun x => x ∉ S) b}
  have hu : IsAntichain (· ≤ ·) U := by
    intro a ha b hb hab hle
    exact hab (le_antisymm hle (hb.2 ha.1 hle))
  let fin := WellQuasiOrderedLE.finite_of_isAntichain hu
  refine ⟨fin.toFinset, fun a => ⟨?_, ?_⟩⟩
  · intro h b hb hle
    exact (fin.mem_toFinset.mp hb).1 (hS hle h)
  · intro ha
    by_contra hn
    obtain ⟨b, hb, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun x => x ∉ S) a hn
    exact ha b (fin.mem_toFinset.mpr hm) hb

private def region {d : ℕ} (G : Finset (Exp d)) (s : Exp d) (D : ℕ) : Finset (Exp d) :=
  (Finsupp.finite_of_degree_le (σ := Fin d) D).toFinset.filter fun a => s ≤ a ∧ ∀ b ∈ G, ¬ b ≤ a

private theorem mem_region {d D : ℕ} {a s : Exp d} {G : Finset (Exp d)} :
    a ∈ region G s D ↔ a.degree ≤ D ∧ s ≤ a ∧ ∀ b ∈ G, ¬ b ≤ a := by
  simp [region]

theorem card_degree_le_exponents (d D : ℕ) :
    Nat.card {a : Fin d →₀ ℕ // a.degree ≤ D} = (D+d).choose d := by
  let T := {a : Exp d | a.degree ≤ D}
  letI : Fintype T := (Finsupp.finite_of_degree_le (σ := Fin d) D).fintype
  change Nat.card T = _
  rw [Nat.card_eq_fintype_card]
  exact (Module.finrank_eq_card_basis (basisRestrictSupport ℚ T)).symm.trans (finrank_degree_bound ℚ d D)

private theorem empty_region_card {d : ℕ} (s : Exp d) (D : ℕ) (hD : s.degree ≤ D) :
    (region ∅ s D).card = (D - s.degree + d).choose d := by
  let e : (region ∅ s D) ≃ {a : Exp d // a.degree ≤ D-s.degree} := {
    toFun a := ⟨a.val - s, by
      obtain ⟨hd, hs, -⟩ := mem_region.mp a.property
      have eqv := congrArg Finsupp.degree (tsub_add_cancel_of_le hs)
      rw [map_add] at eqv
      omega⟩
    invFun b := ⟨b.val + s, mem_region.mpr ⟨by rw [map_add]; have := b.property; omega,
      by exact le_add_self, by simp⟩⟩
    left_inv a := Subtype.ext (tsub_add_cancel_of_le (mem_region.mp a.property).2.1)
    right_inv b := Subtype.ext (add_tsub_cancel_right ..) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, card_degree_le_exponents]

private theorem region_partition {d : ℕ} (G : Finset (Exp d)) (b s : Exp d) (D : ℕ) :
    (region (insert b G) s D).card + (region G (s ⊔ b) D).card = (region G s D).card := by
  have e₁ : region (insert b G) s D = (region G s D).filter fun x => ¬ b ≤ x := by
    ext x
    simp only [mem_region, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have e₂ : region G (s ⊔ b) D = (region G s D).filter fun x => b ≤ x := by
    ext x
    simp only [mem_region, Finset.mem_filter, sup_le_iff]
    tauto
  rw [e₁, e₂, Nat.add_comm, Finset.card_filter_add_card_filter_not]

private theorem region_eventual_polynomial {d : ℕ} (G : Finset (Exp d)) (s : Exp d) :
    ∃ H : Polynomial ℚ, ∃ N : ℕ, ∀ D ≥ N, H.eval (D : ℚ) = (region G s D).card := by
  induction G using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨Polynomial.preHilbertPoly ℚ d s.degree, s.degree, fun D hD => ?_⟩
    rw [empty_region_card _ _ hD, Polynomial.preHilbertPoly_eq_choose_sub_add _ _ hD]
  | insert b G hb ih =>
    obtain ⟨H, N, hH⟩ := ih s
    obtain ⟨H', N', hH'⟩ := ih (s ⊔ b)
    refine ⟨H-H', max N N', fun D hD => ?_⟩
    rw [Polynomial.eval_sub, hH _ ((le_max_left ..).trans hD), hH' _ ((le_max_right ..).trans hD)]
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (region_partition G b s D).symm)

/-- The affine Hilbert function of an arbitrary polynomial ideal agrees eventually, at
all sufficiently large degrees, with a rational polynomial. -/
theorem exists_affine_hilbert_polynomial {E : Type*} [Field E] {d : ℕ} (I : Ideal (GridPolynomial E d)) :
    ∃ H : Polynomial ℚ, ∃ N : ℕ, ∀ D ≥ N, H.eval (D : ℚ) = hilbertFunctionNat I D := by
  let S := {a : Exp d | IsStandard I a}
  obtain ⟨G, hG⟩ := finite_monomial_obstructions S (fun _ _ hab hs => standard_of_le hab hs)
  obtain ⟨H, N, hH⟩ := region_eventual_polynomial G 0
  refine ⟨H, N, fun D hD => ?_⟩
  letI := (standardThrough_finite I D).fintype
  rw [hH D hD, hilbertFunctionNat_eq_standard, Set.ncard_eq_toFinset_card']
  congr 2
  ext a
  simp only [mem_region, zero_le, true_and, Set.mem_toFinset]
  change (a.degree ≤ D ∧ ∀ b ∈ G, ¬ b ≤ a) ↔ a ∈ S ∧ a.degree ≤ D
  rw [hG]
  tauto

variable {E : Type*} [Field E] {d : ℕ}

theorem standard_obstructions (I : Ideal (GridPolynomial E d)) :
    ∃ G : Finset (Fin d →₀ ℕ), ∀ a, IsStandard I a ↔ ∀ b ∈ G, ¬b ≤ a :=
  finite_monomial_obstructions {a | IsStandard I a} (fun _ _ hab hs => standard_of_le hab hs)

def affineHilbertPolynomial (I : Ideal (GridPolynomial E d)) : Polynomial ℚ :=
  (exists_affine_hilbert_polynomial I).choose

theorem affineHilbertPolynomial_eventual (I : Ideal (GridPolynomial E d)) :
    ∃ N : ℕ, ∀ D ≥ N, (affineHilbertPolynomial I).eval (D : ℚ) = hilbertFunctionNat I D :=
  (exists_affine_hilbert_polynomial I).choose_spec

theorem affineHilbertPolynomial_unique (I : Ideal (GridPolynomial E d)) {H : Polynomial ℚ}
    (h : ∃ N : ℕ, ∀ D ≥ N, H.eval (D : ℚ) = hilbertFunctionNat I D) :
    H = affineHilbertPolynomial I := by
  obtain ⟨N, h⟩ := h
  obtain ⟨M, hM⟩ := affineHilbertPolynomial_eventual I
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioi_infinite (max N M)).image (Nat.cast_injective (R := ℚ)).injOn).mono
  rintro x ⟨n, hn, rfl⟩
  have hn' : max N M ≤ n := (Set.mem_Ioi.mp hn).le
  exact (h _ ((le_max_left ..).trans hn')).trans (hM _ ((le_max_right ..).trans hn')).symm

/-- Multiplicity of the affine total-degree filtration in leading-coefficient form. -/
def affineMultiplicity (I : Ideal (GridPolynomial E d)) : ℚ :=
  (affineHilbertPolynomial I).natDegree.factorial * (affineHilbertPolynomial I).leadingCoeff

end
end Nikodym
