import Oddtown.Cube
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block

namespace Oddtown
open Matrix Finset
open scoped Classical
noncomputable section

/-- The columns of Mₙ are all binary vectors of length n. -/
def allBinaryColumns (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Finset (Fin n)) K :=
  Matrix.of fun i A => indicator K A i

/-- Construction 1 in Figure 1. -/
def figureMatrix (K : Type*) [Field K] (a b : ℕ) :
    Matrix (Finset (Fin a) ⊕ Fin b) (Fin a ⊕ Finset (Fin b)) K :=
  fromBlocks (allBinaryColumns K a)ᵀ 0 0 (allBinaryColumns K b)

variable (K : Type*) [Field K] (a b : ℕ)

theorem allBinaryColumns_rank (n : ℕ) : (allBinaryColumns K n).rank=n := by
  have one : (allBinaryColumns K n).submatrix id (fun i => {i})=1 := by
    ext i j
    simp [allBinaryColumns,indicator,one_apply]
  apply le_antisymm
  · simpa using (allBinaryColumns K n)ᵀ.rank_le_card_width
  · simpa [one] using (allBinaryColumns K n).rank_submatrix_le id (fun i => {i})

theorem figure_dimensions :
    Fintype.card (Finset (Fin a) ⊕ Fin b)=2^a+b ∧
      Fintype.card (Fin a ⊕ Finset (Fin b))=a+2^b := by simp

theorem figure_binary (i j) : figureMatrix K a b i j=0 ∨ figureMatrix K a b i j=1 := by
  cases i <;> cases j <;>
    simp [figureMatrix,fromBlocks,allBinaryColumns,indicator] <;> exact em' _

theorem figure_distinct_rows : Function.Injective (figureMatrix K a b) := by
  intro i j eq
  rcases i with A|i <;> rcases j with B|j
  · congr 1
    ext x
    have h := congrFun eq (.inl x)
    change indicator K A x=indicator K B x at h
    by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp_all [indicator]
  · have h := congrFun eq (.inr {j})
    change 0=indicator K {j} j at h
    simp [indicator] at h
  · have h := congrFun eq (.inr {i})
    change indicator K {i} i=0 at h
    simp [indicator] at h
  · have h := congrFun eq (.inr {i})
    change indicator K {i} i=indicator K {i} j at h
    by_contra ne
    have diff : j≠i := fun same => ne (congrArg Sum.inr same.symm)
    simp [indicator,diff] at h

theorem figure_distinct_columns : Function.Injective (figureMatrix K a b)ᵀ := by
  intro i j eq
  rcases i with i|A <;> rcases j with j|B
  · have h := congrFun eq (.inl {i})
    change indicator K {i} i=indicator K {i} j at h
    by_contra ne
    have diff : j≠i := fun same => ne (congrArg Sum.inl same.symm)
    simp [indicator,diff] at h
  · have h := congrFun eq (.inl {i})
    change indicator K {i} i=0 at h
    simp [indicator] at h
  · have h := congrFun eq (.inl {j})
    change 0=indicator K {j} j at h
    simp [indicator] at h
  · congr 1
    ext x
    have h := congrFun eq (.inr x)
    change indicator K A x=indicator K B x at h
    by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp_all [indicator]

/-- The identity minor and the factorization through a+b coordinates
give the exact rank of the block matrix, over any field. -/
theorem figure_rank : (figureMatrix K a b).rank=a+b := by
  let L := fromBlocks (allBinaryColumns K a)ᵀ 0 0 (1 : Matrix (Fin b) (Fin b) K)
  let R := fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0 (allBinaryColumns K b)
  have fac : figureMatrix K a b=L*R := by simp [figureMatrix,L,R,fromBlocks_multiply]
  let pickRow : Fin a ⊕ Fin b → Finset (Fin a) ⊕ Fin b := Sum.map (fun i => {i}) id
  let pickCol : Fin a ⊕ Fin b → Fin a ⊕ Finset (Fin b) := Sum.map id (fun j => {j})
  have one : (figureMatrix K a b).submatrix pickRow pickCol=1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [submatrix,figureMatrix,pickRow,pickCol,fromBlocks,allBinaryColumns,indicator,
        one_apply,eq_comm]
  apply le_antisymm
  · rw [fac]
    simpa using (rank_mul_le_left L R).trans L.rank_le_card_width
  · simpa [one] using (figureMatrix K a b).rank_submatrix_le pickRow pickCol

end
end Oddtown
