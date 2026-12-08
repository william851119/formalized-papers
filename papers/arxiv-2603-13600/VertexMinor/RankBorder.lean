import VertexMinor.RankCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace VertexMinor.Rank
open Matrix Finset Module SimpleGraph Submodule
open scoped Classical
noncomputable section
abbrev K := ZMod 2
variable {I : Type*} [Fintype I] {n : ℕ}

/-- Adjoin a column to the left of the original matrix. -/
def addColumn (A : Matrix I (Fin n) K) (w : I → K) : Matrix I (Fin (n+1)) K :=
  (Fin.cons w A.col)ᵀ

omit [Fintype I] in
private theorem range_columns (A : Matrix I (Fin n) K) (w : I → K) :
    Set.range (addColumn A w).col = {w} ∪ Set.range A.col := by
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩
  · rintro (h|⟨i,rfl⟩)
    · exact ⟨0,h.symm⟩
    · exact ⟨i.succ,rfl⟩

theorem rank_addColumn (A : Matrix I (Fin n) K) (w : I → K) :
    (addColumn A w).rank = A.rank + if w∈LinearMap.range A.mulVecLin then 0 else 1 := by
  rw [rank_eq_finrank_span_cols,range_columns,span_union,sup_comm,←Matrix.range_mulVecLin]
  change _=finrank K (LinearMap.range A.mulVecLin) + _
  by_cases member : w∈LinearMap.range A.mulVecLin
  · rw [if_pos member,add_zero,sup_eq_left.mpr]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr member)
  · rw [if_neg member]
    exact finrank_sup_span_singleton member

/-- Border a symmetric matrix by a zero diagonal entry and its new adjacency vector. -/
def bordered (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K := addColumn (addColumn A w)ᵀ (Fin.cons 0 w)

private theorem transpose_action (A : Matrix (Fin n) (Fin n) K) (w x : Fin n→K) :
    (addColumn A w)ᵀ *ᵥ x = Fin.cons (w ⬝ᵥ x) (Aᵀ *ᵥ x) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem rank_bordered (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K)
    (symm : A.IsSymm) (alternating : ∀ x : Fin n → K, x ⬝ᵥ (A *ᵥ x)=0) :
    (bordered A w).rank=A.rank + if w∈LinearMap.range A.mulVecLin then 0 else 2 := by
  have member : Fin.cons 0 w∈LinearMap.range (addColumn A w)ᵀ.mulVecLin ↔
      w∈LinearMap.range A.mulVecLin := by
    constructor
    · rintro ⟨x,h⟩
      change (addColumn A w)ᵀ *ᵥ x=_ at h
      rw [transpose_action,symm.eq] at h
      exact ⟨x,funext (fun i => congrFun h i.succ)⟩
    · rintro ⟨x,rfl⟩
      refine ⟨x,?_⟩
      change (addColumn A (A *ᵥ x))ᵀ *ᵥ x=_
      rw [transpose_action,symm.eq,dotProduct_comm,alternating x]
      rfl
  rw [bordered,rank_addColumn,rank_transpose,rank_addColumn]
  by_cases h : w∈LinearMap.range A.mulVecLin
  · simp only [if_pos h,if_pos (member.mpr h),add_zero]
  · simp only [if_neg h,if_neg (fun yes => h (member.mp yes))]

/-- In characteristic two a symmetric zero-diagonal adjacency matrix has zero
quadratic form: each off-diagonal product occurs twice. -/
theorem alternating_adj (G : SimpleGraph (Fin n)) (x : Fin n → K) :
    x ⬝ᵥ ((G.adjMatrix K) *ᵥ x)=0 := by
  let f := fun (i j : Fin n) => if i<j ∧ G.Adj i j then x i*x j else 0
  have pair (i j : Fin n) : (if G.Adj i j then x i*x j else 0)=f i j+f j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp [f,lt,not_lt_of_ge lt.le]
    · simp [f]
    · simp [f,gt,not_lt_of_ge gt.le,G.adj_comm j i,mul_comm (x j)]
  rw [G.dotProduct_mulVec_adjMatrix]
  simp_rw [pair,sum_add_distrib]
  rw [sum_comm (f:=fun i j => f j i)]
  exact CharTwo.add_self_eq_zero _

end
end VertexMinor.Rank
