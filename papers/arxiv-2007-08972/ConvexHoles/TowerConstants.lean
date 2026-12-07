import ConvexHoles.RationalPole
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace ConvexHoles.Tower
open WithZero
open scoped WithZero Classical
noncomputable section

variable {K : Type} [Field K]

theorem residue_cases (v : Valuation K ℤᵐ⁰) (binary : BinaryResidues v)
    (c : IsLocalRing.ResidueField v.valuationSubring) : c=0 ∨ c=1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rcases binary a a.property with h|h
  · left
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (v.mem_maximalIdeal_iff.mpr h)
  · right
    apply sub_eq_zero.mp
    change IsLocalRing.residue v.valuationSubring a-1=0
    rw [←(IsLocalRing.residue v.valuationSubring).map_one,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (v.mem_maximalIdeal_iff.mpr h)

theorem cardinal_at_binary_place (v : Valuation K ℤᵐ⁰) (binary : BinaryResidues v) :
    Nat.card (IsLocalRing.ResidueField v.valuationSubring)=2 := by
  let g : Bool → IsLocalRing.ResidueField v.valuationSubring := fun b => if b then 1 else 0
  have bij : Function.Bijective g := by
    constructor
    · intro a b eq
      cases a <;> cases b <;> simp_all [g]
    · intro c
      rcases residue_cases v binary c with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  simpa using Nat.card_congr (Equiv.ofBijective g bij).symm

private theorem integral_value_one [Algebra (ZMod 2) K] (v : Valuation K ℤᵐ⁰) {x : K}
    (alg : IsIntegral (ZMod 2) x) (ne : x≠0) : v x=1 := by
  let E := IntermediateField.adjoin (ZMod 2) ({x} : Set K)
  letI : FiniteDimensional (ZMod 2) E := IntermediateField.adjoin.finiteDimensional alg
  letI : Finite E := Module.finite_of_finite (ZMod 2)
  letI : Fintype E := Fintype.ofFinite _
  let y : E := ⟨x,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have yn : y≠0 := fun e => ne (congrArg Subtype.val e)
  let m := Fintype.card E-1
  have positive : 0<m := Nat.sub_pos_of_lt Fintype.one_lt_card
  have one : x^m=1 := congrArg (fun a : E => (a:K)) (FiniteField.pow_card_sub_one_eq_one y yn)
  have prod := congrArg v one
  rw [map_pow,map_one] at prod
  rcases lt_trichotomy (v x) 1 with lt|eq|gt
  · exact False.elim ((pow_lt_one₀ zero_le' lt positive.ne').ne prod)
  · exact eq
  · exact False.elim ((one_lt_pow₀ gt positive.ne').ne' prod)

/-- A rational binary place forces the full constant field to be F₂:
every element algebraic over F₂ is zero or one. -/
theorem full_constants [Algebra (ZMod 2) K] (v : Valuation K ℤᵐ⁰) (binary : BinaryResidues v)
    {x : K} (alg : IsIntegral (ZMod 2) x) : x=0 ∨ x=1 := by
  by_cases zero : x=0
  · exact Or.inl zero
  have unit := integral_value_one v alg zero
  rcases binary x unit.le with h|h
  · exact False.elim (h.ne unit)
  · right
    by_contra ne
    exact h.ne (integral_value_one v (alg.sub isIntegral_one) (sub_ne_zero.mpr ne))

end
end ConvexHoles.Tower
