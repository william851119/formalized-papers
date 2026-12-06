import Spread.TestSpace
import Kakeya.ConstraintSplit
import Kakeya.HighCounts

namespace Spread
open Kakeya
open scoped Classical
noncomputable section

/-- The high-order conditions on a single normalized line, split at order U. -/
def highIndices (s γ n U R : ℕ) : Finset (Exponent s × ℕ) :=
  indexFibers ((boundedExponents s n).filter fun i => i.degree < n)
    fun i => Finset.Ico (U-i.degree) (R-i.degree/γ)

@[simp] theorem mem_highIndices {s γ n U R : ℕ} (i : Exponent s) (j : ℕ) :
    (i,j) ∈ highIndices s γ n U R ↔
      i.degree < n ∧ j < R - i.degree / γ ∧ U ≤ i.degree + j := by
  simp only [highIndices,mem_indexFibers,Finset.mem_filter,mem_boundedExponents,Finset.mem_Ico]
  omega

/-- The finite codimension estimate in (4.2). The low jet at p is shared across
all directions and the remaining conditions are recorded in each direction. -/
theorem point_codimension_bound {F : Type*} [Field F] {s γ n U R : ℕ} (hU : 0<U)
    (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    Module.finrank F (Poly (Fin (s+1)) F ⧸ pointSpace γ n R p B) ≤
      (U+s).choose (s+1) + B.card*(highIndices s γ n U R).card := by
  let L₀ : Poly (Fin (s+1)) F →ₗ[F] (↥(boundedExponents (s+1) (U-1)) → F) :=
    LinearMap.pi fun a => (MvPolynomial.aeval p).toLinearMap.comp (hasse a.val)
  let L := L₀.prod (conditions p B (highIndices s γ n U R))
  have sub : L.ker ≤ pointSpace γ n R p B := by
    intro f h
    have zero := LinearMap.mem_ker.mp h
    have van : Vanishes U p f := by
      intro a ha
      exact congrFun (congrArg Prod.fst zero) ⟨a,mem_boundedExponents.mpr (by omega)⟩
    apply (mem_pointSpace ..).mpr
    intro b hb i hi j hj
    by_cases low : i.degree+j<U
    · exact low_lineCoefficient p b i j U low f van
    · exact congrFun (congrArg Prod.snd zero)
        (⟨b,hb⟩,⟨(i,j),(Spread.mem_highIndices ..).mpr ⟨hi,hj,by omega⟩⟩)
  haveI : Module.Finite F (Poly (Fin (s+1)) F ⧸ L.ker) :=
    Module.Finite.equiv L.quotKerEquivRange.symm
  have le := LinearMap.finrank_range_le (Submodule.factor sub)
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective sub),finrank_top] at le
  apply le.trans
  rw [L.quotKerEquivRange.finrank_eq]
  apply (Submodule.finrank_le L.range).trans_eq
  simp [Module.finrank_prod,card_boundedExponents,show U-1+(s+1)=U+s by omega]

/-- Exact count including the fractional loss from the slope 1/γ. -/
theorem high_count_exact {s γ n U R : ℕ} (hn : 0<n) (hnU : n≤U) (hUR : U≤R) :
    (highIndices s γ n U R).card =
      (R-U)*(n+s-1).choose s + (Kakeya.highIndices s γ n n).card := by
  rw [highIndices,card_indexFibers,Kakeya.high_fibers _ _ _ _ le_rfl hn]
  have e : ((boundedExponents s n).filter fun i => i.degree<n) = boundedExponents s (n-1) := by
    ext i; simp; omega
  rw [e]
  calc
    _ = ∑ i ∈ boundedExponents s (n-1), ((R-U)+(i.degree-i.degree/γ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have := mem_boundedExponents.mp hi
      have := Nat.div_le_self i.degree γ
      rw [Nat.card_Ico]
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [card_boundedExponents,show n-1+s=n+s-1 by omega,Nat.mul_comm]

end
end Spread
