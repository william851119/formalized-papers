import Nikodym.StandardMonomials
import Nikodym.SparsePolynomial

/-! Independent coordinates identified by the free directions of the standard monomials. -/

namespace Nikodym

open MvPolynomial MonomialOrder
open scoped MonomialOrder
variable {E : Type*} [Field E] {d : ℕ}

/-- If every monomial in some coordinates is standard, no nonzero polynomial
in those coordinates can be a relation in the affine coordinate ring. -/
theorem independent_of_standard_coordinates (I : Ideal (GridPolynomial E d)) (s : Finset (Fin d))
    (std : ∀ a : Fin d →₀ ℕ, a.support ⊆ s → IsStandard I a) :
    AlgebraicIndependent E (fun i : s ↦ Ideal.Quotient.mk I (X (i:Fin d))) := by
  classical
  rw [algebraicIndependent_iff_injective_aeval]
  let inc := (Subtype.val : s → Fin d)
  let π := Ideal.Quotient.mkₐ E I
  have eq : aeval (R := E) (fun i : s ↦ Ideal.Quotient.mk I (X (i:Fin d))) =
      π.comp (rename inc) := by
    ext i
    simp [π,inc]
  rw [eq]
  refine (injective_iff_map_eq_zero _).mpr (fun f hf ↦ ?_)
  by_contra hne
  let g := rename (R := E) inc f
  have ng : g ≠ 0 := fun eq ↦ hne (rename_injective inc Subtype.val_injective (eq.trans (map_zero _).symm))
  have ig : g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hf
  apply std (degLex.degree g) ?_ g ig ng le_rfl
  have leading := degLex.degree_mem_support ng
  rw [show g = rename inc f from rfl,support_rename_of_injective Subtype.val_injective] at leading
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp leading
  rw [← ha]
  intro i hi
  by_contra hout
  apply Finsupp.mem_support_iff.mp hi
  exact Finsupp.mapDomain_notin_range a i (by simpa [inc] using hout)

/-- Every coordinate whose exponent exceeds all finite obstructions is a free
direction for that standard monomial. Their number is bounded by trdeg. -/
theorem count_large_coordinates (I : Ideal (GridPolynomial E d)) (r B : ℕ)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ I) = r)
    (G : Finset (Fin d →₀ ℕ)) (obs : ∀ a, IsStandard I a ↔ ∀ b ∈ G, ¬ b ≤ a)
    (bound : ∀ b ∈ G, ∀ i, b i ≤ B) (a : Fin d →₀ ℕ) (ha : IsStandard I a) :
    (Finset.univ.filter (fun i ↦ B ≤ a i)).card ≤ r := by
  classical
  let s := Finset.univ.filter (fun i ↦ B ≤ a i)
  have std (x : Fin d →₀ ℕ) (hx : x.support ⊆ s) : IsStandard I x := by
    apply (obs x).mpr
    intro b hb below
    apply (obs a).mp ha b hb
    intro i
    by_cases hi : i ∈ x.support
    · exact (bound b hb i).trans ((Finset.mem_filter.mp (hx hi)).2)
    · have eq := Finsupp.notMem_support_iff.mp hi
      exact (below i).trans (eq ▸ Nat.zero_le _)
  have h := (independent_of_standard_coordinates I s std).lift_cardinalMk_le_trdeg
  rw [dim,Cardinal.mk_fintype] at h
  simpa only [Fintype.card_coe,Cardinal.lift_natCast, Nat.cast_le] using h

end Nikodym
